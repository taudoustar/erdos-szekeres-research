"""Checks for 重复标记与三层斜边.md. Python 3.10+, standard library.

The test cases and modular ranks supplement the proofs. No random check
is used as an assumption in the proof.
"""
from argparse import ArgumentParser
from collections import Counter
from csv import writer
from itertools import combinations, permutations, product
from math import comb
from random import Random

from circle_blocks import verify
from circle_cap import data, short, tri
from convex_check import hull
from high_terms import family, lower
from interval_wedge import flag_sample, peak, rank, trace, PRIME
from pressure import paths, R, solve
from turn_strips import measure


def B(r, t):
    return tri(r)-tri(max(0, r-t))


def u(s, p, t):
    return min(s, max(0, s+t-p-1))


def penalties(F, A, D, C, stats):
    # Do not reorient the sides. Test every width at once.
    m, p, _ = solve(F, A, D, C)
    choices = paths(F, A, D, C)
    size = sum(map(R, A, D, C))
    assert max(y for y, _, _ in choices) == m
    stats["paths"] += len(choices)
    first = lambda mask: (mask & -mask).bit_length()-1
    pay = lambda m: sum(a for i, a in enumerate(A) if m >> i & 1)
    for t in range(1, m+1):
        loss = [max(0, c-t, d+r-t) for c, d, r in zip(C, D, p)]
        charges = [0]*len(A)
        X = [0]*len(A)
        for L in range(t+1, m+1):
            y, pre, hits = min((z for z in choices if z[0] >= L),
                               key=lambda z: (first(z[2]), -z[0]))
            j = first(hits)
            fee = max(0, loss[j]-(y-L))
            assert pay(pre)+fee >= L-t
            charges[j] += fee
            X = [x+((pre >> i) & 1) for i, x in enumerate(X)]
        assert all(v <= tri(z) for v, z in zip(charges, loss))
        d1 = tuple(d+x for d, x in zip(D, X))
        c1 = tuple(c+x for c, x in zip(C, X))
        assert solve(F, A, d1, c1)[0] == m
        extra = sum(a*x for a, x in zip(A, X))
        assert tri(m-t) <= extra+sum(charges)
        assert size+extra == sum(map(R, A, d1, c1)) <= tri(m)
        assert size <= B(m, t)+sum(map(tri, loss))
        stats["penalties"] += 1
        stats["repeated"] += int(any(v > z for v, z in zip(charges, loss)))


def projected(word, rng, stats):
    # Use the generic interval parametrization. Project to the first
    # t coordinates and measure the rank in V tensor Y modulo PRIME.
    m = peak(word)
    price = [(s, max(p, s-1)) for s, p in trace(word)]
    for _ in range(5):
        cols = flag_sample(word, m, rng)
        ok = True
        for t in range(1, m+1):
            def rows():
                for block in cols:
                    for x, y in combinations(block, 2):
                        row = {}
                        for i, (a, b) in enumerate(zip(x, y)):
                            for j in range(t):
                                v = (a*y[j]-b*x[j]) % PRIME
                                if v:
                                    row[i*t+j] = v
                        yield row
            dim = rank(rows())
            if not sum(u(s, p, t) for s, p in price) <= dim <= B(m, t):
                ok = False
                break
        if ok:
            stats["matrices"] += m
            return
    raise AssertionError(word)


def bands(w, v, extra, stats, sharp=False):
    F, s = data(w, v), tuple(map(abs, v))
    r, b, _ = measure(s, F)
    m = r+extra
    p = tuple(max(x-1, y) for x, y in zip(s, b))
    stats["words"] += 1
    stats["wrap"] += int(not short(w, range(len(w))))
    for a in range((m+1)//2):
        M, S, P, H = lower(m, s, p, F, a)
        if not S:
            break
        _, beta, gamma = measure(tuple(x+a for x in S), H)
        assert all(max(x-1, y-a) <= z < M and x+max(0, q-a) <= M
                   for x, y, z, q in zip(S, beta, P, gamma))
        if a:
            stats["shifted"] += 1
        if a and M >= 4:
            active = [i for i in range(len(S)) if u(S[i], P[i], 3)]
            if active and P[active[0]] == S[active[0]]+1:
                i = active[0]
                stats["border"] += 1
                if all(any((H[i] >> j & 1) == flag and S[j] == bound
                           for j in active[1:]) for flag, bound in
                       enumerate((P[i], M-S[i]))):
                    stats["both"] += 1
        for t in range(1, M+1):
            val = sum(u(x, y, t) for x, y in zip(S, P))
            direct = sum(max(0, x-max(a, m-t-(m-1-y))) for x, y in zip(s, p)
                         if m-1-y >= a)
            assert val == direct <= B(M, t)
            if sharp:
                assert val == B(M, t)
            stats["widths"] += 1
    for k in range(1, (m+1)//2+1):
        score = sum(comb(x, k)*comb(m-1-y, k-1) for x, y in zip(s, p))
        assert score <= comb(m+1, 2*k)
        if sharp:
            assert score == comb(m+1, 2*k)
        stats["moments"] += 1


def tests():
    stats = Counter()
    for n in range(1, 5):
        for perm in permutations(range(2, n+1)):
            for e in product((1, -1), repeat=n-1):
                w = (1,)+tuple(x*y for x, y in zip(perm, e))
                for v in product((1, -1, 2, -2), repeat=n):
                    bands(w, v, 0, stats)
    print("small", dict(stats), flush=True)
    rng = Random(921378)
    stats = Counter()
    for i in range(3200):
        n = rng.randint(2, 11)
        w = tuple(x*rng.choice((1, -1)) for x in rng.sample(range(1, n+1), n))
        v = tuple(rng.randint(1, 6)*rng.choice((-1, 1)) for _ in w)
        bands(w, v, rng.randrange(3), stats)
        if i < 900:
            C = tuple(rng.randint(1, 4) for _ in w)
            A = tuple(rng.randint(1, c) for c in C)
            D = tuple(rng.randint(1, c) for c in C)
            penalties(data(w, v), A, D, C, stats)
        if i < 350:
            word = tuple(zip(map(abs, w), rng.choices((-2, -1, 1, 2, 3), k=n)))
            if peak(word) <= 9:
                projected(word, rng, stats)
    print("random", dict(stats), flush=True)
    stats = Counter()
    for m in range(2, 19):
        for j in range(1, m):
            bands(*family(m, j), 0, stats, sharp=True)
    print("sharp", dict(stats), flush=True)


def example(save):
    points, h = verify(*family(8, 4), 8)
    assert len(points) == 256 and h == 9 and (0, 0) not in hull(points)
    print("example", len(points), "hull", len(hull(points)), "maximum", h)
    if save:
        with open(save, "w", encoding="utf-8", newline="") as out:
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
        example(args.save)
    if not args.test and not args.save:
        parser.print_help()
