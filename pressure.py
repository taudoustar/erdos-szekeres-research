"""Tests for 对侧秩与斜边计数.md, Python 3.10+ standard library.

Signed positions are as in circle_blocks.py. For each word the program
reconstructs the boosted paths, expands to unit directions and recomputes
the rank independently on the expanded word.
"""
from argparse import ArgumentParser
from collections import Counter
from csv import writer
from functools import lru_cache
from itertools import combinations, permutations, product
from random import Random

from circle_blocks import circular, verify
from circle_cap import data, short, tri
from convex_check import hull, turn
from semicircle import geometry, realize


def R(a, b, c):
    return sum(min(b, c-j) for j in range(a))


def solve(F, a, b, c):
    n = len(F)
    @lru_cache(None)
    def score(S):
        if not S:
            return 0
        u = S & -S
        i = u.bit_length()-1
        T = S ^ u
        return max(score(T), c[i], a[i]+score(T & F[i]), b[i]+score(T & ~F[i]))
    allset = (1 << n)-1
    beta = tuple(score((allset ^ ((2 << i)-1)) & ~F[i]) for i in range(n))
    gamma = tuple(score(f) for f in F)
    return score(allset), beta, gamma


def paths(F, a, b, c):
    # prefix and hit masks. The prefix stops just before the first hit.
    n = len(a)
    def visit(S, weight, pre, hits):
        while S:
            bit = S & -S
            S ^= bit
            i = bit.bit_length()-1
            yield weight+c[i], pre, hits | bit
            if S & F[i]:
                yield from visit(S & F[i], weight+a[i], pre if hits else pre | bit, hits)
            if S & ~F[i]:
                yield from visit(S & ~F[i], weight+b[i], pre, hits | bit)
    return list(visit((1 << n)-1, 0, 0, 0))


def expand(w, signs, a, b, c):
    # The block in its preferred angular direction consists of a descending
    # run of length min(b,c-j) at each j. All times are chronological.
    k = 0
    rows = {}
    for i, e in enumerate(signs, 1):
        values = []
        for j in range(a[i-1]):
            h = min(b[i-1], c[i-1]-j)
            values.extend(range(k+h, k, -1))
            k += h
        rows[i] = values if e > 0 else values[::-1]
    return tuple(y if x > 0 else -y for x in w for y in rows[abs(x)])


def shorten(F, a, b, c):
    m, p, q = solve(F, a, b, c)
    rev = [y+v > x+u for x, y, u, v in zip(a, b, q, p)]
    # If the F side is cheaper, relabel it as the G side.
    full = (1 << len(F))-1
    G = tuple(((full ^ ((2 << i)-1)) ^ f) if rev[i] else f
              for i, f in enumerate(F))
    av = tuple(v if r else u for u, v, r in zip(a, b, rev))
    bv = tuple(u if r else v for u, v, r in zip(a, b, rev))
    return G, av, bv, rev, m


def check(w, signs, a, b, c, stats, direct=False):
    n = len(w)
    F = data(w, signs)
    orig, p, q = solve(F, a, b, c)
    t0 = max(max(c), max(min(x+u, y+v) for x, y, u, v in zip(a, b, q, p)))
    F, a, b, rev, m = shorten(F, a, b, c)
    signs = tuple(-s if r else s for s, r in zip(signs, rev))
    assert orig == m and F == data(w, signs)
    m, p, _ = solve(F, a, b, c)
    t = max(max(c), max(x+y for x, y in zip(b, p)))
    assert t == t0
    P = paths(F, a, b, c)
    assert max(y for y, _, _ in P) == m
    def val(v, mask):
        return sum(x for i, x in enumerate(v) if mask >> i & 1)
    for y, pre, hits in P:
        assert pre < (hits & -hits) and y <= val(a, pre)+t
    boosts = [0]*n
    for L in range(t+1, m+1):
        y0, pre, hit = min((p for p in P if p[0] >= L),
                           key=lambda p: p[2] & -p[2])
        assert y0 >= L and val(a, pre) >= L-t
        for y, _, hits in P:
            assert (pre & hits).bit_count() <= int(y < L)
        boosts = [v+((pre >> i) & 1) for i, v in enumerate(boosts)]
    assert all(y+val(boosts, hit) <= m for y, _, hit in P)
    new_b = tuple(x+y for x, y in zip(b, boosts))
    new_c = tuple(x+y for x, y in zip(c, boosts))
    assert solve(F, a, new_b, new_c)[0] == m
    old = sum(map(R, a, b, c))
    new = sum(map(R, a, new_b, new_c))
    assert old+tri(m-t) <= new <= tri(m)
    assert new-old == sum(x*y for x, y in zip(a, boosts))
    stats["words"] += 1
    stats["paths"] += len(P)
    stats["boosted"] += int(m > t)
    stats["tight"] += int(old+tri(m-t) == tri(m))
    stats["reversed"] += int(any(rev))
    if direct:
        u = expand(w, signs, a, new_b, new_c)
        assert len(u) == new
        # A terminal bound above a+b-1 need not be attained in the expansion.
        level = circular(u, (1,)*len(u), slow=(new <= 24))[0]
        assert level <= m
        if all(z < x+y for x, y, z in zip(a, b, c)):
            assert level == m
        stats["expanded"] += 1
    return m, t, old


def family(m, t):
    # t unit blocks in each of the first m-t groups and a final staircase.
    v = (1,)*((m-t)*t)+tuple(range(t, 0, -1))
    w = tuple(i*t+j for i in range(m-t+1) for j in range(t, 0, -1))
    if 1 < t < m:
        w = tuple(-1 if x == 1 else x for x in w)
        v = (-1,)+v[1:]
        assert not short(w, tuple(range(len(w))))
    return w, v


def tests():
    stats = Counter()
    for n in range(1, 5):
        for perm in permutations(range(2, n+1)):
            for orientation in product((1, -1), repeat=n-1):
                w = (1,)+tuple(x*y for x, y in zip(perm, orientation))
                for v in product((1, -1, 2, -2), repeat=n):
                    s = tuple(map(abs, v))
                    check(w, v, s, (1,)*n, s, stats, stats["words"] % 19 == 0)
    print(dict(stats), flush=True)
    rng = Random(135791)
    stats = Counter()
    for z in range(1600):
        n = rng.randint(2, 10)
        w = tuple(x*rng.choice((1, -1)) for x in rng.sample(range(1, n+1), n))
        v = tuple(rng.choice((1, -1)) for _ in w)
        c = tuple(rng.randint(1, 5) for _ in w)
        a = tuple(rng.randint(1, m) for m in c)
        b = tuple(rng.randint(1, m) for m in c)
        check(w, v, a, b, c, stats, z < 200)
    print(dict(stats), flush=True)
    stats = Counter()
    for m in range(1, 17):
        for t in range(1, m+1):
            w, v = family(m, t)
            l, p, _ = circular(w, v)
            assert l == m and max(p)+1 == t
            assert sum(map(abs, v)) == tri(m)-tri(m-t)
            if m <= 6:
                s = tuple(map(abs, v))
                assert check(w, v, s, (1,)*len(v), s, stats, True) == (m, t, tri(m)-tri(m-t))
    print("sharp", tri(16), "paths for m<=6", dict(stats))


def sides(points, t):
    found = []
    for i in range(1, len(points)):
        hit = set()
        for subset in combinations(points[i+1:], t):
            signs = {int(turn(points[0], points[i], p) > 0) for p in subset}
            if len(signs) == 1 and len(hull([points[0], points[i], *subset])) == t+2:
                hit.update(signs)
        if len(hit) == 2:
            found.append(i)
    return found


def single(file):
    w, v = family(6, 3)
    s = tuple(map(abs, v))
    word = tuple(-x for x in expand(w, v, s, (1,)*len(v), s))
    assert geometry(word, brute=True)[0] == 6
    P = realize(word)
    assert len(P) == 16 and not sides(P, 3)
    print("single", word, len(P), "hull", len(hull(P)))
    if file:
        with open(file, "w", encoding="utf-8", newline="") as stream:
            csv = writer(stream)
            csv.writerow(("x", "y"))
            csv.writerows(P)


def sample(file):
    w, v = family(6, 3)
    P, h = verify(w, v, 6)
    assert len(P) == 32 and h == 7 and (0, 0) not in hull(P)
    print("sample", len(P), "hull", len(hull(P)), "maximum", h)
    if file:
        with open(file, "w", encoding="utf-8", newline="") as stream:
            csv = writer(stream)
            csv.writerow(("x", "y"))
            csv.writerows(P)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--test", action="store_true")
    parser.add_argument("--save")
    parser.add_argument("--single")
    args = parser.parse_args()
    if args.test:
        tests()
    single(args.single)
    sample(args.save)
