"""Exact checks for 三组射线的上界.md and 空组与凸链.md.

Run python -B hull_ranks.py. Python 3.10+, standard library.
All directions, hulls and ranks are computed in the original affine plane.
"""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction
from functools import cmp_to_key
from itertools import combinations, groupby
from math import lcm
from random import Random

from convex_check import hull, lower_example, max_convex, turn


def runs(P, p):
    rays = [(s*(x-p[0]), s*(y-p[1]), s, (x, y))
            for x, y in P if (x, y) != p for s in (1, -1)]

    def half(a):
        return int(a[1] < 0 or a[1] == 0 and a[0] < 0)

    def compare(a, b):
        return half(a) - half(b) or a[1]*b[0] - a[0]*b[1]

    rays.sort(key=cmp_to_key(compare))
    assert all(a[0]*b[1] != a[1]*b[0] for a, b in zip(rays, rays[1:]+rays[:1]))
    j = next(i for i, a in enumerate(rays) if a[2] > rays[i-1][2])
    return [tuple(a[3] for a in group)
            for sign, group in groupby(rays[j:]+rays[:j], lambda a: a[2])
            if sign == 1]


def ending(G, sign):
    # Longest convex chain in the angular order, measured in vertices
    # of G. The common vertex p closing the chain is not counted.
    pair = {}
    best = {}
    for j, q in enumerate(G):
        best[q] = 1
        for i, a in enumerate(G[:j]):
            pair[i, j] = 1+max([1]+[pair[b, i] for b in range(i)
                                      if sign*turn(G[b], a, q) > 0])
            best[q] = max(best[q], pair[i, j])
    return best


def rank_row(p, groups, H, brute_limit):
    first, last = {}, {}
    for G in groups:
        if not set(G).intersection(H):
            continue
        L, R = ending(G[::-1], -1), ending(G, 1)
        if len(G) <= brute_limit:
            # Independent of the recurrence. Enumerate every candidate
            # subset for small groups and check its convex hull directly.
            f, b = dict.fromkeys(G, 1), dict.fromkeys(G, 1)
            for size in range(2, len(G)+1):
                for W in combinations(G, size):
                    if len(hull((p,)+W)) == size+1:
                        f[W[0]] = b[W[-1]] = size
            assert (f, b) == (L, R)
        first.update(L)
        last.update(R)
    return tuple((first[a], last[a]) for a in H)


def side_arc(H, p, q):
    """Indices strictly to the left of pq, in the order on the hull arc."""
    J = {i for i, a in enumerate(H) if turn(p, q, a) > 0}
    n = len(H)
    assert 0 < len(J) < n
    f, = [i for i in J if (i-1) % n not in J]
    arc = [(f+j) % n for j in range(len(J))]
    assert set(arc) == J
    return arc


def check(P, brute_limit=0):
    H = hull(P)
    h, k = len(H), len(max_convex(P))
    G = {p: runs(P, p) for p in P if p not in H}
    pos = {p: {a: i for i, W in enumerate(w) for a in W}
           for p, w in G.items()}
    row = {p: rank_row(p, w, H, brute_limit) for p, w in G.items()}
    empty = {}
    stats = Counter(sets=1)
    for p, groups in G.items():
        d = len(groups)
        assert d >= 3 and d % 2
        at, X = pos[p], row[p]
        empty[p] = set(range(d)) - {at[a] for a in H}
        assert d - len(empty[p]) >= 3
        for i, a in enumerate(H):
            l, r = X[i]
            assert 1 <= l and 1 <= r and l+r <= k
            if d == 3:
                assert max(l, r) <= k-2
            for j, b in enumerate(H):
                if i == j:
                    continue
                gap = (at[a]-at[b]) % d
                if gap == 0:
                    if turn(p, b, a) > 0:
                        assert X[j][0] > l and X[j][1] < r
                elif gap <= d//2:
                    assert l+X[j][1]+(i-j) % h <= k
        stats['rows'] += 1

    def side(p, q):
        arc = side_arc(H, p, q)
        for s, i in enumerate(arc):
            if pos[p][H[i]] == pos[p][q]:
                assert row[p][i][1] > row[q][i][1]
            if pos[q][H[i]] == pos[q][p]:
                assert row[p][i][0] < row[q][i][0]
            for t, j in enumerate(arc[:s+1]):
                assert row[p][i][0] + 1 + row[q][j][1] + s-t <= k
        if len(G[p]) == 3:
            e = (arc[-1]+1) % h
            a = pos[p][q]
            assert pos[p][H[e-1]] == (a+1) % 3
            assert pos[p][H[e]] == (a+2) % 3
            assert a in {pos[p][H[arc[0]-1]], pos[p][H[arc[0]]]}
        return frozenset(H[i] for i in arc)

    def pattern(p):
        d, E = len(G[p]), empty[p]
        t = d//2
        assert len(E) == 2
        i, = [a for a in E if (a+t) % d in E]
        S = frozenset(a for a in H if 0 < (pos[p][a]-i) % d < t)
        assert t-1 <= len(S) <= h-t
        return G[p][i], G[p][(i+t) % d], S

    edges = {p: set() for p in G}
    for p, q in combinations(G, 2):
        A, B = side(p, q), side(q, p)
        assert A | B == set(H) and not A & B
        hidden = pos[p][q] in empty[p] and pos[q][p] in empty[q]
        stats['pairs'] += 1
        if row[p] == row[q]:
            assert hidden
        if not hidden or max(len(empty[p]), len(empty[q])) > 2:
            continue
        F, D, S = pattern(p)
        U, V, T = pattern(q)
        assert S == T
        if q in F:
            assert p in V and S == A
            edges[p].add(q)
        else:
            assert q in D and p in U and S == B
            edges[q].add(p)
        stats['relations'] += 1
        if row[p] == row[q]:
            stats['equal'] += 1

    for p, Y in edges.items():
        for q in Y:
            assert edges[q] <= Y
        assert p not in Y
    # The number of successors strictly decreases along every edge.
    path = {}
    for p in sorted(G, key=lambda p: len(edges[p])):
        path[p] = [p]+max((path[q] for q in edges[p]), key=len, default=[])
        if not edges[p]:
            continue
        X = path[p]
        F, D, S = pattern(p)
        q = X[-1]
        for w in D:
            for z in pattern(q)[0]:
                W = [w]+X+[z]+list(S)
                assert len(hull(W)) == len(W) <= k
        assert len(X) <= min(k-len(S)-2, 2*k-h-4)
        assert len(hull([p,q]+list(set(H)-S))) == 2+h-len(S)
        stats['extended'] += 1
    return stats, row, G, empty, path


def example(k, h, t):
    """Sharp example with d=2t+1 and h hull vertices. Return P and the chain."""
    s = max(t-1, h+2-k)
    m = k-2-s
    assert t >= 2 and 2*t-1 <= h <= k and t-1 <= s <= h-t and m >= 2
    signs = []
    for i in range(2*t-1):
        size = 1
        if i == 0:
            size += h-s-t
        if i == 1:
            size += s-(t-1)
        signs += [(-1 if i % 2 == 0 else 1)]*size
    H = []
    for j, sign in enumerate(signs):
        u = Fraction(j+1, 4*h)
        H.append((sign*2*u/(1+u*u), sign*(1-u*u)/(1+u*u)))
    delta = Fraction(1, 1000*h*h*(m+2))
    W = [(delta*i, (delta*i)**2) for i in range(m+2)]
    scale = lcm(*(a.denominator for p in H+W for a in p))
    P = [(int(x*scale), int(y*scale)) for x,y in H+W]
    assert set(hull(P)) == set(P[:h])
    return P, P[h+1:-1]


def main():
    parser = ArgumentParser()
    parser.add_argument('--full', action='store_true',
                        help='also exhaust groups of size >12 in the small examples')
    limit = 30 if parser.parse_args().full else 12
    stats = Counter()
    for k in range(4, 9):
        P = lower_example(k+1)
        stats += check(P, limit if k <= 5 else 0)[0]
        Q = [p for p in P if len(runs(P,p)) <= 3]
        stats += check(Q, limit if k <= 5 else 0)[0]
    print('Classical examples and their restrictions:', dict(stats))

    stats = Counter()
    for k in range(5, 14):
        for h in range(3, k+1):
            for t in range(2, (h+1)//2+1):
                m = min(k-t-1, 2*k-h-4)
                if m < 2:
                    continue
                P, X = example(k, h, t)
                assert len(X) == m and len(max_convex(P)) == k
                st, row, G, E, path = check(P, limit)
                assert len({row[p] for p in X}) == 1
                assert all(len(G[p]) == 2*t+1 and len(E[p]) == 2 for p in X)
                assert path[X[0]] == X
                stats += st
    print('Sharp examples:', dict(stats))

    g = Random(31415)
    stats = Counter()
    for _ in range(700):
        P = list(enumerate(g.sample(range(10**10), g.randrange(6,16))))
        stats += check(P, limit)[0]
    print('Random examples:', dict(stats))


if __name__ == '__main__':
    main()
