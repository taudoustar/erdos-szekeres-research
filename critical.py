"""Local checks for 临界高次项与平方误差.md. Standard library, Python 3.10+.

These are tests, not a finite reduction of the theorem. The numerical
inequalities used for the whole range are also proved in Critical.lean.
"""
from argparse import ArgumentParser
from collections import Counter
from csv import writer
from fractions import Fraction
from itertools import permutations, product
from math import comb, prod
from random import Random

from circle_cap import data, short, tri
from circle_blocks import verify
from convex_check import hull
from high_terms import family, lower, pack, paired, valid
from interval_wedge import J
from turn_strips import measure


def numbers():
    for r in range(2, 9):
        def rho(j):
            if r <= 5:
                return max(Fraction(1, 3), Fraction(j, j+2*r-3),
                           Fraction(j+1, j+2*r-1))
            return max(Fraction(1, 3), Fraction(j, j+2*r-4))
        z = sum(t*t*prod(rho(j) for j in range(t+1, 2*r))
                for t in range(1, r))
        assert z <= Fraction(4, 5)
        print("r", r, "ratio sum", z)
    assert Fraction(45*8**2*5**9, 16*9**9) < 1
    for k in range(2, 257):
        d = lambda x: comb(x+k-2, x)
        q = lambda a: sum(t*t*d(a+t) for t in range((k+2-2*a)//2))
        b = d(1)*d(k)
        left = q(0)+d(1)*q(1)
        assert left <= b+d(1)*35*(k == 6) and q(0)+d(k+1) <= 2*b
        if k <= 8:
            print("k", k, "Q0 Q1 sum allowance", q(0), q(1), left, b)


def pure(F, mask):
    return all(not (r & mask) for i, r in enumerate(F) if mask >> i & 1)


def star(s, p, F, mask, stats):
    if pure(F, mask):
        return None
    stats["star"] += 1
    nodes = [i for i in range(len(s)) if mask >> i & 1]
    j = max(i for i in nodes if F[i] & mask)
    x = F[j] & mask
    assert x.bit_count() == 1
    h = x.bit_length()-1
    c = j if nodes[0] != j and F[nodes[0]] >> j & 1 else h
    assert s[c] == 1 and pure(F, mask ^ (1 << c))
    assert s[next(i for i in nodes if i != c)] == 1
    assert sum(s[i] for i in nodes) <= tri(max(2, max(p[i]+1 for i in nodes)))
    return c


def groups(k, a, n, s, p, F, stats):
    valid(n, s, p, F, a > 0)
    assert sum(s) <= tri(n)
    d = lambda x: comb(x+k-2, x)
    diff = (tri(n)-sum(s))*d(a)
    q = 0
    for t in range(1, n):
        u = n-t
        e = paired(n, s, p, t)-2*tri(u)
        diff -= e*d(a+t)
        if 2*t+1 >= n:
            if u > 1 or a > 0:
                assert e <= 0
            else:
                assert e <= 1
        else:
            q += d(a+t)*t*t
            v = sum(min(x, t) for x, y in zip(s, p) if y >= u)
            overlap = sum(x-t for x, y in zip(s, p) if x > t and y < u)
            assert e+2*tri(u)+v == sum(s)+overlap
            assert overlap <= tri(n-2*t) and e+v <= t*t
    if a:
        stats["inner"] += 1
        assert diff >= 0 and 5*q <= 4*d(a+n-1)
    return diff*d(a), q*d(a)


def check(k, s, p, F, stats):
    m = k+2
    assert len(p) == len(s)
    valid(m, s, p, F, False)
    f = lambda i, j: (F[i] >> j) & 1
    ids = range(len(s))
    full = (1 << len(s))-1
    w = lambda i: comb(k+i-1, i)
    B = lambda i: comb(k+i-1, k)
    cost = lambda i: B(s[i])*w(m-1-p[i])
    target = comb(3*k+1, 2*k)
    actual = sum(map(cost, ids))
    assert actual <= target
    stats["tested"] += 1
    stats["tight"] += (actual == target)
    strong = True
    for i in ids:
        later = full ^ ((2 << i)-1)
        for side, cap in ((F[i], m-s[i]), (later ^ F[i], p[i])):
            if not pure(F, side):
                assert cap == m-1
                strong = False
                star(s, p, F, side, stats)
    if not strong:
        stats["not_strong"] += 1
        stats["tight_not_strong"] += (actual == target)
    vals = [groups(k, a, *lower(m, s, p, F, a), stats) for a in range((m+1)//2)]
    assert sum(x for x, _ in vals) == target-actual
    # Test each direct packing whenever its hypotheses hold.
    direct = False
    for z in ids:
        if s[z] != p[z]+1:
            continue
        if s[z] >= 2 and any(f(z, j) and s[j] >= 2 for j in ids):
            pack(m, s, p, F, z)
            stats["long_pivot"] += 1
            direct = True
        if s[z] == m:
            assert z == 0 and F[z] == 0
            if not strong:
                assert max(s[1:]) <= m-2
                assert w(m-2)*w(1) >= w(m-1)
            stats["top"] += 1
            direct = True
        if s[z] == m-1:
            X = [i for i in range(z) if not f(i, z)]
            Y = [i for i in ids if f(z, i) or (i < z and f(i, z))]
            assert all(p[i] == m-1 for i in X)
            assert all(s[i] == 1 for i in Y)
            assert all(f(i, j) == (i in X) for i in X+Y for j in X+Y if i < j)
            assert sum(s[i] for i in X)+len(Y) <= m
            assert sum(map(cost, X+Y)) <= B(m)
            stats["next_top"] += 1
            direct = True
    if direct:
        return
    e0, q0 = vals[0]
    e1, q1 = vals[1]
    assert e0+e1 >= 0
    d = lambda t: comb(t+k-2, t)
    n, ss, pp, ff = lower(m, s, p, F, 1)
    if ss:
        assert paired(m, s, p, m-1) <= 2
        assert paired(n, ss, pp, n-1) <= 1
        assert e0+q0 >= 0
        if k == 6:
            if max(pp) >= 4:
                assert paired(n, ss, pp, 2) <= 2*tri(4)+3
                stats["k6_top"] += 1
            else:
                assert paired(n, ss, pp, 4) < 2*tri(2)
                stats["k6_bottom"] += 1
        assert e1+q1 >= d(1)*(d(k)+35*(k == 6))
    else:
        assert e0+q0+d(m-1) >= 0 and e1 >= 2*d(1)*d(k)
        stats["empty"] += 1


def from_original(w, v, k, stats, tight=False):
    s = tuple(map(abs, v))
    F = data(w, v)
    l, b, _ = measure(s, F)
    if l > 3*k:
        return
    tags = [(i, x) for i, y in enumerate(s)
            for x in range(y, min(y, b[i]+1)-1, -1)]
    ss = tuple(x for i, x in tags)
    ff = tuple(sum(1 << t for t, (j, _) in enumerate(tags) if F[i] >> j & 1)
               for i, _ in tags)
    _, pp, _ = measure(ss, ff)
    m, x, p, f = lower(3*k, ss, pp, ff, k-1)
    value = sum(J(3*k, k, a, c) for a, c in zip(s, b))
    assert value == sum(comb(y+k-1, k)*comb(2*k-q, k-1) for y, q in zip(x, p))
    if tight:
        assert value == comb(3*k+1, 2*k)
    check(k, x, p, f, stats)


def tests():
    stats = Counter()
    for k in (2, 3, 4, 6):
        for n in range(1, 5):
            graphs = set()
            for perm in permutations(range(2, n+1)):
                for signs in product((1, -1), repeat=n-1):
                    w = (1,)+tuple(i*j for i, j in zip(perm, signs))
                    graphs.update(data(w, v+(1,)) for v in product((1, -1), repeat=n-1))
            for F in sorted(graphs):
                for s in product(range(1, k+3), repeat=n):
                    l, b, _ = measure(tuple(x+k-1 for x in s), F)
                    p = tuple(max(x-1, y-k+1) for x, y in zip(s, b))
                    if l <= 3*k and max(p) < k+2:
                        check(k, s, p, F, stats)
        print("cumulative", k, dict(stats), flush=True)
    rng = Random(2962026)
    stats = Counter()
    for k in (2, 3, 4, 5, 6, 9, 11, 16, 21):
        for _ in range(500):
            n = rng.randint(2, 11)
            w = tuple(x*rng.choice((-1, 1)) for x in rng.sample(range(1, n+1), n))
            v = tuple(rng.randint(1, k+2)*rng.choice((-1, 1)) for _ in w)
            from_original(w, v, k, stats)
    print("random", dict(stats), flush=True)
    stats = Counter()
    for k in range(2, 14):
        for r in range(1, 3*k):
            w, v = family(3*k, r)
            from_original(w, v, k, stats, tight=True)
    print("equality", dict(stats), flush=True)


def sample(save):
    w, v = family(6, 2)
    assert not short(w, (1, 2, 4))
    P, h = verify(w, v, 6)
    assert len(P) == 64 and h == 7 and (0, 0) not in hull(P)
    print("sample", w, v, len(P), len(hull(P)), h)
    if save:
        with open(save, "w", encoding="utf-8", newline="") as stream:
            csv = writer(stream)
            csv.writerow(("x", "y"))
            csv.writerows(P)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--test", action="store_true")
    parser.add_argument("--save")
    args = parser.parse_args()
    numbers()
    if args.test:
        tests()
    sample(args.save)
