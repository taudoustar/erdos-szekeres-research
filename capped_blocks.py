"""Checks for 块长上限与二项式差额.md. Python 3.10+ and local scripts.

A word lists (chronological label, signed length) in angular order.
The input p for check() gives upper bounds on the opposite ranks.
"""
from argparse import ArgumentParser
from collections import Counter
from csv import writer
from functools import lru_cache
from itertools import permutations, product
from math import comb
from random import Random

from interval_wedge import expand, peak, trace, J, F
from nested_cuts import H, E
from circle_blocks import verify as integer_check


def shift(w, t):
    return tuple((i, s+t if s > 0 else s-t) for i, s in w if abs(s)+t > 0)


def lengths(w):
    return {i: abs(s) for i, s in w}


def ranks(w):
    z = dict(zip(sorted(lengths(w)), trace(w)))
    assert all(z[i][0] == abs(a) for i, a in w)
    return {i: z[i][1] for i in z}


def normalize(w):
    """Use only on the uninflated input, when t=0."""
    beta = ranks(w)
    out = []
    for i, a in w:
        v = [((i, -j), j if a > 0 else -j)
             for j in range(abs(a), min(abs(a), beta[i]+1)-1, -1)]
        out.extend(reversed(v) if a > 0 else v)
    z = tuple(out)
    assert peak(z) == peak(w)
    q = ranks(z)
    assert all(abs(a) <= q[i]+1 for i, a in z)
    return z


def rise(x):
    v = []
    for j, y in enumerate(x):
        v.append(1+max((v[k] for k in range(j) if x[k] < y), default=0))
    return v


def triangle(w, r, c, t, stats):
    letters = expand(w)
    blocks = [a for i, a in w for _ in range(abs(a))]
    p = rise(letters)
    q = rise(letters[::-1])[::-1]
    cells = list(zip(p, q))
    assert len(set(cells)) == len(cells)
    assert all(a+b <= r+1 for a, b in cells)
    # The lemma is tested on the entire grid, including empty corners.
    for x in range(1, r+1):
        for y in range(1, r+2-x):
            d = r+2-x-y
            row = [i for i, (a, b) in enumerate(cells) if a >= x and b == y]
            col = [i for i, (a, b) in enumerate(cells) if a == x and b >= y]
            cap = min(d, max(c, d-t))
            assert min(len(row), len(col)) <= cap
            if len(row) > cap:
                assert blocks[row[0]] < 0
            if len(col) > cap:
                assert blocks[col[-1]] > 0
            stats['corners'] += 1
    x = y = 1
    n = total = 0
    for d in range(r, 0, -1):
        row = sum(a >= x and b == y for a, b in cells)
        col = sum(a == x and b >= y for a, b in cells)
        n += min(row, col)
        total += min(d, max(c, d-t))
        if row <= col:
            y += 1
        else:
            x += 1
    assert n == len(cells) <= total == bound(r, r, c, t, 1)
    stats['grids'] += 1


@lru_cache(100000)
def bound(m, r, c, t, k):
    assert 0 <= c <= r <= m and k >= 1 and t >= 0
    h = max(0, r-c-t)
    return (sum(comb(min(j, c), k)*comb(m-j, k-1) for j in range(1, r+1))
            + F(m, k, h))


def check(w, p, m, r, c, t, stats, thorough=False, strict=False):
    assert 1 <= c <= r <= m and t >= 0
    z = lengths(w)
    assert peak(shift(w, t)) <= r+t and peak(w) <= r
    b = ranks(w)
    assert all(z[i] <= c and max(z[i]-1, b[i]) <= p[i] < r for i in z)
    triangle(w, r, c, t, stats)
    if thorough and m == r and not t:
        for k in range(1, (m+1)//2+1):
            assert bound(m, r, c, t, k) == F(m, k, r)

    def value(w, p, m, k):
        return sum(J(m, k, abs(a), p[i]) for i, a in w)
    total = rhs = 0
    for k in range(1, (m+1)//2+1):
        v = value(w, p, m, k)
        u = bound(m, r, c, t, k)
        stats['moments'] += 1
        assert v <= u and (v == u or not strict)
        total += v
        rhs += u
    assert total == sum(E(m, z[i], p[i]) for i in z)
    assert rhs == H(m, c+1)-comb(m-r+c, c)+H(m, max(0, r-c-t))
    if not thorough or m < 3 or (m == r and (t == 0 or c == r)):
        return
    A = tuple((i, a) for i, a in w if p[i] < m-1)
    R, T = (r-1, t-1) if r == m else (r, t)
    assert all(p[i] < R for i, _ in A)
    assert c <= R and peak(shift(A, T)) <= R+T
    terms = []
    for d in range(1, c):
        B = shift(A, -d)
        y = ranks(B)
        P = {i: p[i]-d for i, _ in B}
        assert all(max(y[i], abs(a)-1) <= P[i] < R-d for i, a in B)
        assert peak(shift(B, T+d)) <= R+T
        terms.append((B, P, d))
    for k in range(2, (m+1)//2+1):
        # Verify each child bound, the identity on the left and the
        # inequality in the required direction on the right.
        v = value(A, p, m-1, k)
        u = bound(m-1, R, c, T, k)
        assert v <= u
        for B, P, d in terms:
            a = value(B, P, m-1-d, k-1)
            b = bound(m-1-d, R-d, c-d, T+d, k-1)
            assert a <= b
            v += a
            u += b
        assert v == value(w, p, m, k)
        assert u <= bound(m, r, c, t, k)
        stats['steps'] += 1

def sharp(r, c, t):
    h = max(0, r-c-t)
    assert h <= c
    a = tuple((i+1, min(r-i, c)) for i in range(r))
    b = tuple((r+i+1, h-i) for i in range(h))
    return a[::-1]+b[::-1]


def signed(w):
    return tuple(i for i, a in w), tuple(a for i, a in sorted(w))


def tests(save):
    stats = Counter()
    for n in range(1, 5):
        for order in permutations(range(1, n+1)):
            for sizes in product((-3, -2, 1, 2, 3), repeat=n):
                w = tuple(zip(order, sizes))
                c = max(map(abs, sizes))
                r = peak(w)
                z = normalize(w)
                p = ranks(z)
                b = ranks(w)
                for k in range(1, (r+3)//2+1):
                    assert (sum(J(r+2, k, abs(a), b[i]) for i, a in w)
                            == sum(J(r+2, k, abs(a), p[i]) for i, a in z))
                check(z, p, r+2, r, c, 0, stats)
                for t in (1, 2):
                    r = peak(shift(w, t))-t
                    q = {i: max(abs(a)-1, b[i]) for i, a in w}
                    check(w, q, r, r, c, t, stats)
                stats['small'] += 1
    print('small words', stats, flush=True)
    stats = Counter()
    rng = Random(412106)
    for _ in range(1600):
        n = rng.randint(1, 10)
        w = tuple((i, rng.choice((-1, 1))*rng.randint(1, 5))
                  for i in rng.sample(range(1, n+1), n))
        t = rng.randint(0, 4)
        b = ranks(w)
        r = peak(shift(w, t))-t+rng.randrange(2)
        c = rng.randint(max(map(abs, lengths(w).values())), r)
        m = r+rng.randrange(3)
        p = {i: rng.randint(max(abs(a)-1, b[i]), r-1) for i, a in w}
        check(w, p, m, r, c, t, stats, thorough=True)
        stats['words'] += 1
    print('random words', stats, flush=True)

    stats = Counter()
    for r in range(1, 13):
        for c in range(1, r+1):
            for t in range(max(0, r-2*c), r-c+1):
                w = sharp(r, c, t)
                for m in (r, r+2):
                    check(w, ranks(w), m, r, c, t, stats, thorough=True, strict=True)
                    stats['parameters'] += 1
                if r <= 6:
                    points, k = integer_check(*signed(w), r)
                    assert k == r+1 and len(points) == H(r, c+1)+H(r, r-c-t)
                    stats['integer'] += 1
                    if save and (r, c, t) == (6, 3, 1):
                        with open(save, 'w', newline='', encoding='utf-8') as f:
                            out = writer(f, lineterminator='\n')
                            out.writerow(('x', 'y'))
                            out.writerows(points)
                        print(save, len(points), 'points, maximum', k)
    print('sharp examples', stats)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('assertions are required')
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--test', action='store_true')
    parser.add_argument('--save', help='write the example with r=6, c=3, t=1')
    args = parser.parse_args()
    if args.test:
        tests(args.save)
    else:
        print(sharp(6, 3, 1))
