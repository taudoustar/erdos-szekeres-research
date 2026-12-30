"""Checks for the two-sided count. Standard library, Python 3.10+."""
from argparse import ArgumentParser
from collections import Counter
from csv import writer
from itertools import combinations, permutations, product
from random import Random

from bands import B, u
from circle_blocks import axes, circular, construct, side
from circle_cap import data, short, tri
from cluster_root import chain
from convex_check import hull, turn
from high_terms import family, lower
from pressure import R
from rotation_balls import C
from turn_strips import measure


def bill(d, z, s, A, E):
    x = max(d-E, 0) if E+z == d+1 else 0
    y = max(d-A, 0) if A == s else 0
    w = max(int(z in (0, 1, d)), x+y, tri(x), tri(y))
    return x, y, w


def table(d):
    rows = Counter()
    for z, s, A, E in product(range(d+2), repeat=4):
        if z < s <= A and d+1 <= z+E:
            x, y, w = bill(d, z, s, A, E)
            debit = tri(d)+s-z-R(A, E, d+4)
            assert w >= debit
            rows["total"] += 1
            if debit > 0:
                rows["positive"] += 1
                key = tuple(sorted((x, y)))
                rows[key] = max(rows[key], debit)
    print("table", d, dict(rows))


def restrict(S, P, F, keep):
    return (tuple(S[i] for i in keep), tuple(P[i] for i in keep),
            tuple(sum(1 << j for j, k in enumerate(keep) if f >> k & 1)
                  for f in (F[i] for i in keep)))


def check(m, a, s, p, F, stats, detail=False):
    for d in (3, 4):
        t = m-d
        if t < 4:
            continue
        keep = [i for i in range(len(s)) if u(s[i], p[i], t)]
        if not keep:
            continue
        S, P, H = restrict(s, p, F, keep)
        l, b, g = measure(S, H)
        _, L, Q = measure(tuple(x+a for x in S), H)
        assert l <= m and a >= 1
        assert all(max(x-1, y-a) <= z < m and x+max(0, q-a) <= m
                   for x, y, z, q in zip(S, L, P, Q))
        Z = [max(0, y+1-t) for y in P]
        V = [x-y for x, y in zip(S, Z)]
        assert min(V) >= 1
        W = [y+max(0, tri(x-1)-tri(beta)) for x, y, beta in zip(S, Z, b)]
        assert sum(V) <= B(m, t)
        X, Y = m-g[0], m-b[0]
        assert sum(V[1:])+sum(W[1:])+R(X, Y, m) <= tri(m)
        stats["instances"] += 1
        if detail:
            for i in range(len(S)):
                assert R(m-g[i], m-b[i], m)+sum(V[i+1:])+sum(W[i+1:]) <= tri(m)
                stats["cuts"] += 1
        if all(z in (0, 1, d) for z in Z):
            stats["direct"] += 1
            continue
        v, A, E = (min(x, d+1) for x in (S[0], X, Y))
        x, y, need = bill(d, Z[0], v, A, E)
        assert need <= sum(W[1:])
        assert need+R(A, E, d+4) >= tri(d)+v-Z[0]
        assert R(X, Y, m)+v >= R(A, E, d+4)+S[0]
        stats["saturated"] += int(max(x, y) > 0)
        stats["two"] += int(min(x, y) > 0)
        stats["need3"] += int(need == 3)
        stats["need6"] += int(need == 6)
        stats["tight"] += int(sum(V) == B(m, t))


def word(w, v, a, stats, detail=False):
    F = data(w, v)
    s = tuple(map(abs, v))
    # Use the smallest admissible upper bounds before trimming.
    l, b, _ = measure(s, F)
    p = tuple(max(x-1, y) for x, y in zip(s, b))
    m, s, p, F = lower(l, s, p, F, a)
    check(m, a, s, p, F, stats, detail)


def tests():
    for d in (3, 4):
        table(d)
    stats = Counter()
    for n in range(1, 5):
        for perm in permutations(range(2, n+1)):
            for e in product((1, -1), repeat=n-1):
                w = (1,)+tuple(x*y for x, y in zip(perm, e))
                for v in product((2, -2, 4, -4, 6, -6), repeat=n):
                    word(w, v, 1, stats, True)
    print("small", dict(stats), flush=True)
    rng = Random(531598)
    stats = Counter()
    for _ in range(3500):
        n = rng.randint(3, 13)
        w = tuple(x*rng.choice((1, -1)) for x in rng.sample(range(1, n+1), n))
        v = tuple(rng.randint(1, 9)*rng.choice((-1, 1)) for _ in w)
        word(w, v, rng.randint(1, 3), stats, True)
    print("random", dict(stats), flush=True)
    stats = Counter()
    for m in range(9, 24):
        for r in range(1, m):
            for a in range(1, (m-5)//2):
                word(*family(m, r), a, stats, True)
    print("equality family", dict(stats), flush=True)


def sample(save, full=False):
    w, v = family(10, 5)
    groups = construct(w, v, 10)
    q = axes(w)
    r, b, _ = circular(w, v)
    assert r == 10 and not short(w, range(len(w)))
    points = [(0, 0)]
    for i, (row, s, z) in enumerate(zip(groups, v, b)):
        assert len(row) == C(10, abs(s)-1, 10-z)
        if full:
            assert chain(row, 1) == abs(s)-1
            assert chain(row, -1) == (10-z if abs(s) > 1 else 0)
            # A separately affine determinant has the required strict
            # sign throughout a product of convex sets if it does at all
            # products of their vertices. Keep all ordered pairs in a row.
            outside = hull(points)
            assert all(turn(x, y, a) > 0 for x, y in combinations(row, 2) for a in outside)
            for j in range(i+1, len(w)):
                e = side(q, i, j)
                far = hull(groups[j])
                assert all(e*turn(a, x, y) > 0
                           for a, x, y in product(outside, hull(row), far))
                assert all(e*s*turn(x, y, a) > 0
                           for x, y in combinations(row, 2) for a in far)
        points.extend(row)
    assert len(points) == 1024 and (0, 0) not in hull(points)
    print("sample", len(points), "hull", len(hull(points)), [len(c) for c in groups])
    if save:
        with open(save, "w", newline="", encoding="utf-8") as out:
            csv = writer(out)
            csv.writerow(("x", "y"))
            csv.writerows(points)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--test", action="store_true")
    parser.add_argument("--save")
    args = parser.parse_args()
    if args.test:
        tests()
    if args.save:
        sample(args.save, full=True)
    if not args.test and not args.save:
        parser.print_help()
