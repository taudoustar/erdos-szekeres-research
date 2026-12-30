"""Common steps of the monotone-path labels and exact repeated covers.

Python >=3.10, standard library.  Run python -B common_steps.py --test.
Lengths count edges. Positive = cup, negative = cap. Positions start at 0.
"""
from argparse import ArgumentParser
from functools import lru_cache
from itertools import combinations, product
from math import comb
from random import Random


def labels(n, sign, caps=None):
    """One pair of ending ranks for every edge, then a bit mask for every vertex."""
    inc = [[] for _ in range(n)]
    edges = {}
    a = b = 0
    for j in range(n):
        for i in range(j):
            c = d = 1
            for h, r, s in inc[i]:
                if sign(h, i, j):
                    c = max(c, r+1)
                else:
                    d = max(d, s+1)
            inc[j].append((i, c, d))
            edges[i, j] = c, d
            a, b = max(a, c), max(b, d)
    if caps is not None:
        assert a <= caps[0] and b <= caps[1]
        a, b = caps
    codes = []
    for pairs in inc:
        f = [0]*(a+1)
        g = [0]*(b+1)
        for _, c, d in pairs:
            f[c] = max(f[c], d)
            g[d] = max(g[d], c)
        for h in (f, g):
            for j in range(len(h)-2, 0, -1):
                h[j] = max(h[j], h[j+1])
        x = sum(1 << (j+b-f[j]-1) for j in range(1, a+1))
        y = sum(1 << (b-j+g[j]) for j in range(1, b+1))
        assert x ^ y == (1 << (a+b))-1
        codes.append(x)
    assert len(set(codes)) == n
    return a, b, codes, edges


def optimum(a, b, u, v=0):
    """Largest universally guaranteed minimum number of memberships."""
    if min(a, b) == 0:
        return (u if a else 0)+(v if b else 0)
    k, r = divmod(u-v, a+b)
    return v+k*a+max(0, r-b)


def cover(a, b, codes, u, v=0):
    """Return u sets that shorten cups and v sets that shorten caps."""
    if not a+b:
        return [()] * u, [()] * v
    x = [tuple(i for i, h in enumerate(codes) if h >> (s % (a+b)) & 1)
         for s in range(u)]
    y = [tuple(i for i, h in enumerate(codes) if not (h >> (s % (a+b)) & 1))
         for s in range(v)]
    return x, y


def chain_bounds(seq, sign):
    """Independent brute-force check on tiny restrictions."""
    a = b = 0
    for h in range(2, len(seq)+1):
        for sub in combinations(seq, h):
            t = [sign(*sub[j:j+3]) for j in range(h-2)]
            if all(t):
                a = h-1
            if not any(t):
                b = h-1
    return a, b


def check(n, sign, random):
    a, b, codes, _ = labels(n, sign)
    full = (1 << (a+b))-1
    for k in range(1, n+1):
        for seq in combinations(range(n), k):
            x = y = full
            for i in seq:
                x &= codes[i]
                y &= full ^ codes[i]
            c, d = chain_bounds(seq, sign)
            assert c+x.bit_count() <= a and d+y.bit_count() <= b
    u, v = random.randrange(30), random.randrange(30)
    if a*b:
        xs, ys = cover(a, b, codes, u, v)
        assert all(chain_bounds(s, sign)[0] < a for s in set(xs))
        assert all(chain_bounds(s, sign)[1] < b for s in set(ys))
        assert min(sum(i in t for t in xs+ys) for i in range(n)) >= optimum(a, b, u, v)
    return 2**n-1


@lru_cache(None)
def exact(a, b, u, v):
    """Minimax on the two child clusters. Does not use the closed formula."""
    if a == 0 or b == 0:
        return u*int(a > 0)+v*int(b > 0)
    return max(min(i+exact(a-1, b, u-i, v-j),
                   j+exact(a, b-1, u-i, v-j))
               for i in range(u+1) for j in range(v+1))


def extremal(a, b):
    """Integer E(a,b). Edge budgets decrease to 0 in one coordinate."""
    h = a+b
    return sorted((sum(4**i for i in c), sum(16**i for i in c))
                  for c in combinations(range(h), b))


def turn(points):
    def sign(i, j, k):
        x, y = points[i]
        u, v = points[j]
        r, s = points[k]
        d = (u-x)*(s-y)-(r-x)*(v-y)
        assert d
        return d > 0
    return sign


def test(deep=False):
    r = Random(9867)
    n_cases = n_sect = n_dp = n_geom = 0
    for n in range(1, 6):
        triples = list(combinations(range(n), 3))
        for mask in range(1 << len(triples)):
            c = {e: bool(mask >> i & 1) for i, e in enumerate(triples)}
            n_sect += check(n, lambda i,j,k: c[i,j,k], r)
            n_cases += 1
    for n in range(6, 11 if deep else 9):
        triples = list(combinations(range(n), 3))
        for _ in range(180 if deep else 36):
            c = {e: bool(r.randrange(2)) for e in triples}
            n_sect += check(n, lambda i,j,k: c[i,j,k], r)
            n_cases += 1
    for a in range(1, 7):
        for b in range(1, (11 if deep else 9)-a):
            points = extremal(a,b)
            assert len(points) == comb(a+b,a)
            aa, bb, codes, _ = labels(len(points), turn(points))
            assert (aa, bb) == (a,b)
            n_geom += 1
    for a,b,u,v in product(range(8), range(8), range(24), range(24)):
        f = optimum(a,b,u,v)
        assert f == exact(a,b,u,v)
        if a+b:
            assert f == min(max(v+k*a, u-(k+1)*b) for k in range(-25,25))
        n_dp += 1
    print(f"{n_cases} triple colourings, {n_sect} nonempty restrictions, "
          f"{n_geom} integer examples, {n_dp} mixed cover values: OK")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--test", action="store_true")
    parser.add_argument("--deep", action="store_true")
    args = parser.parse_args()
    if args.test:
        test(args.deep)
    else:
        parser.print_help()
