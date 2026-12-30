"""Check the sliding inequalities and the geometric examples in 半圈中的递增子序列.md.

Python 3.10+, standard library and convex_check.py from the same directory.
  python -B semicircle.py --test
  python -B semicircle.py --sample --save radial11.csv
  python -B semicircle.py 7
"""
from argparse import ArgumentParser
from bisect import bisect_left
from collections import Counter
from csv import writer
from itertools import combinations, permutations, product
from math import comb
from random import Random

from convex_check import hull, max_convex, turn

SAMPLE = (-1, 7, 6, 9, 5, 8, 10, -4, -3, -2)


def tails(xs):
    t = []
    for x in xs:
        i = bisect_left(t, x)
        if i == len(t):
            t.append(x)
        else:
            t[i] = x
    return set(t)


def labels(xs):
    """Map each surviving start to its extra entry among the suffix tails."""
    out, prev = {}, set()
    for i in range(len(xs)-1, -1, -1):
        now = tails(xs[i:])
        assert prev <= now and len(now-prev) <= 1
        if now != prev:
            out[i], = now-prev
        prev = now
    assert set(out.values()) == prev
    return out


def crossings(a, b):
    return sum(x+y > 0 for x in a for y in b)


def rect(r, p, q):
    """Number of 0 <= x < p, 0 <= y < q, x+y < r."""
    return sum(min(q, r-x) for x in range(min(p, r)))


def clipped(r, p, q):
    word = []
    for i in range(p):
        offset = len(word)
        word.extend(range(offset+min(q, r-i), offset, -1))
    return tuple(word)


def verify(w):
    """Return r, k and the nonnegative gap in the first inequality of (3)."""
    n = len(w)
    assert sorted(map(abs, w)) == list(range(1, n+1))
    size = 2*n
    z = (tuple(w)+tuple(-x for x in w))*2
    h = [len(tails(z[i:i+n])) for i in range(size)]
    short = [len(tails(z[i+1:i+n])) for i in range(size)]
    d = [h[i]-short[i] for i in range(size)]
    e = [h[(i+1) % size]-short[i] for i in range(size)]
    assert set(d+e) <= {0, 1}
    a, temp = [], []
    for i in range(size):
        x = z[i+n]
        old = labels(z[i:i+n])
        after = labels(z[i+1:i+n+1])
        old_chain = {j for j in range(n) if d[(i+j) % size]}
        assert old_chain <= set(old)
        assert all(j-1 in after and after[j-1] >= old[j] for j in old_chain if j)
        a.append({v for j, v in old.items() if j not in old_chain})
        temp.append({v for j, v in after.items() if j+1 not in old_chain})
        assert len(a[i]) == h[(i+n) % size]-sum(e[(i+j) % size] for j in range(n))
        assert x in temp[i] and len(temp[i]) == len(a[i])+e[i]
        for y in a[i] | temp[i] | {-n-1}:
            assert (sum(v > y for v in temp[i]) + int(x == y)
                    <= sum(v > y for v in a[i])+e[i])
    slack = 0
    for i in range(size):
        j = (i+n) % size
        assert a[(i+1) % size] <= temp[i]
        left = 1+crossings(a[(i+1) % size], a[(j+1) % size])
        right = crossings(a[i], a[j])+e[i]*len(a[j])+e[j]*len(a[i])+e[i]*e[j]
        assert left <= 1+crossings(temp[i], temp[j]) <= right
        slack += right-left
    k, r = sum(e), max(h)
    gap = sum(x*y for x, y in zip(h, e))-comb(k, 2)-n
    assert slack == 2*gap and 0 <= gap <= k*r-comb(k, 2)-n
    assert n <= comb(r+1, 2)
    for i in range(n):
        p, q = h[i], h[i+n]
        u = sum(e[i:i+n])
        v = k-u
        assert u <= q and v <= p
        assert n+gap <= rect(r, u, p)+rect(r, v, q)-u*v <= rect(r, p, q)
    if n == comb(r+1, 2):
        assert k in (r, r+1) and all(not y or x == r for x, y in zip(h, e))
    return r, k, gap


def extremal(r):
    return tuple(-i for i in clipped(r, r, r))


def realize(w):
    n = len(w)
    p = [(0, 0)]*(n+1)
    for j, v in enumerate(w, 1):
        x = (1 if v < 0 else -1)*(2*n+1)**abs(v)
        p[abs(v)] = x, j*x
    return p


def geometry(w, brute=False):
    r, k, gap = verify(w)
    p = realize(w)
    for i, j, l in combinations(range(len(p)), 3):
        assert turn(p[i], p[j], p[l])*turn(p[0], p[j], p[l]) > 0
    assert len(max_convex(p)) == r+1
    if brute:
        for subset in combinations(p, r+2):
            assert len(hull(subset)) < r+2
    return r, k, gap


def tests():
    # Rotate the labels of the circle so -1 is first. Reflect to arrange that
    # the representative of 2 is negative. For n=1 there is only one case.
    cases = Counter()
    fine = Counter()
    for n in range(1, 7):
        for suffix in permutations(range(2, n+1)):
            for signs in product((1, -1), repeat=max(n-2, 0)):
                w = (-1,) + tuple(-2 if j == 2 else j*signs[j-3] for j in suffix)
                r, k, _ = geometry(w, brute=True)
                cases[n] += 1
                fine[n, r, k] += 1
    assert sum(cases.values()) == 2142
    assert sum(v for (n, r, k), v in fine.items() if n == 6 and r == 3) == 256
    print('normalized signed words through N=6', dict(cases))
    rng = Random(20261229)
    count = 0
    for n in range(7, 25):
        for j in range(32):
            w = tuple(rng.choice((-1, 1))*z for z in rng.sample(range(1, n+1), n))
            geometry(w)
            count += 1
    print('additional signed words with integer coordinates', count)
    for r in range(1, 11):
        w = extremal(r)
        assert len(w) == comb(r+1, 2)
        assert geometry(w, brute=(r <= 5))[0] == r
    assert geometry(SAMPLE, brute=True) == (4, 5, 0)
    full = SAMPLE+tuple(-v for v in SAMPLE)
    assert all(any(v > 0 for v in full[i:i+10]) for i in range(10))
    assert all(any(v < 0 for v in full[i:i+10]) for i in range(10))
    print('sharp constructions r=1..10 and mixed sample OK')
    sharp = 0
    for r in range(1, 9):
        for p, q in product(range(1, r+1), repeat=2):
            w = clipped(r, p, q)
            assert len(w) == rect(r, p, q)
            assert len(tails(w)) == p and len(tails([-v for v in w])) == q
            assert geometry(w)[0] <= r
            sharp += 1
    z = [(5, 1), (4, 1), (3, 2), (1, 0), (2, -2), (0, 0)]
    assert len(max_convex(z)) == 4
    assert all(turn(z[i], z[j], z[l])*turn(z[0], z[j], z[l]) > 0
               for i, j, l in combinations(range(6), 3))
    assert all(turn(a, b, c)*turn(b, c, d) < 0
               for a, b, c, d in combinations(sorted(z), 4))
    assert len(z)-1 > rect(3, 2, 2)
    print('two opposite halves, sharp constructions', sharp, 'projection example OK')


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument('n', nargs='?', type=int, default=6, help='target polygon size')
    p.add_argument('--test', action='store_true')
    p.add_argument('--sample', action='store_true', help='mixed 11-point example')
    p.add_argument('--save', help='write integer coordinates as CSV')
    args = p.parse_args()
    if args.n < 3:
        p.error('n must be at least 3')
    if not __debug__:
        p.error('assertions are required')
    if args.test:
        tests()
    w = SAMPLE if args.sample else extremal(args.n-2)
    r, k, gap = geometry(w)
    print('points', len(w)+1, 'largest convex subset', r+1, 'k', k, 'gap', gap)
    if args.save:
        with open(args.save, 'w', encoding='utf-8', newline='') as f:
            out = writer(f, lineterminator='\n')
            out.writerow(('x', 'y'))
            out.writerows(realize(w))


if __name__ == '__main__':
    main()
