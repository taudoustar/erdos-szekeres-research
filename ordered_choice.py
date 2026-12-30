"""Face selection, thinning and geometric tests for 删去一块后的双向选择.md.

All positions and blocks here are zero-based, except the one-based colours in
the test strings. Python 3.10 or newer, standard library, plus adjacent_rows.py.
"""
import argparse
import csv
from itertools import combinations, product
from math import comb
from random import Random
from adjacent_rows import make_case, check_geometry
from collections import Counter

DATA = [
    (27, [(3, 11, 15), (7, 19, 23)], [1, 0],
     "3:11 4:17 4:16 2:5 2:6 2:4 3:17 4:20 2:3 4:21 2:7 3:14 3:18 3:22 2:9 3:13 4:18 1:8 3:15 3:12 2:14 4:19 4:25 3:21 1:3 4:24 1:4 4:15 2:8 3:20 3:16 2:16 2:11 2:10 2:12 1:5 4:26 2:18 3:19 1:7 2:17 4:23 4:22 2:13 1:1 1:2 1:6 2:15"),
    (27, [(3, 11, 15), (7, 19, 23)], [2, 0],
     "1:8 3:16 1:2 3:11 2:16 2:15 3:21 3:17 1:5 4:15 3:14 2:17 1:4 2:14 2:8 4:21 4:26 3:12 2:9 4:17 3:13 2:3 4:16 2:6 4:18 1:1 3:15 2:18 2:10 1:6 4:20 3:20 4:24 1:7 4:23 2:4 4:22 3:22 2:7 4:19 4:25 2:13 2:11 3:18 3:19 1:3 2:12 2:5"),
    (37, [(3, 14, 19), (6, 23, 31), (10, 27, 35)], [1, 0, 0],
     "3:20 3:14 4:19 4:30 2:5 3:15 4:26 4:23 4:21 3:19 3:17 4:28 4:24 4:20 2:6 2:3 4:29 3:16 3:26 2:4 3:25 1:11 1:8 4:32 1:7 4:22 3:24 4:31 4:27 2:10 3:31 3:27 2:23 3:21 3:22 2:7 3:30 3:28 2:24 2:8 1:2 2:25 2:22 4:33 1:10 2:18 3:29 4:36 2:12 1:5 2:20 4:35 3:23 3:33 2:13 1:1 2:19 2:11 2:15 1:3 3:18 2:21 1:6 2:16 1:9 2:9 1:4 2:26 2:17 4:25 4:34 3:34 3:32 2:14"),
    (25, [(2, 11, 19), (2, 11, 23), (3, 14, 23), (7, 14, 23)], [0, 0, 1, 1],
     "2:15 2:2 3:11 2:4 2:8 3:20 4:22 3:13 2:14 2:9 2:3 2:11 1:5 3:17 1:3 4:24 4:19 3:21 2:10 2:7 3:16 1:6 3:18 1:4 4:23 2:12 3:22 3:12 2:13 3:19 2:6 3:14 4:21 4:20 2:5 1:1 3:15 1:2"),
]

def follows(t, u, h, g=0):
    return u[h] < t[h+1] and all(x+g <= y for x, y in zip(t, u))


def advance(D, pred, h, g=0):
    return {u for u in D if any(follows(t, u, h, g) for t in pred)}


def live(D, B, k, g):
    reachable = set(D)
    result = []
    for h in range(k):
        marked = {t for t in reachable if h in B[t]}
        result.append(marked)
        if h+1 < k:
            reachable = advance(D, marked, h, g)
    return result


def thin(D, B, k, g, r):
    """Return the kept set. Code injectivity is checked on every run."""
    removed = set()
    for h, L in enumerate(live(D, B, k, g)[:-1]):
        i = h+1
        ready = {t for t in L if any(s[i] == t[i] and
                 all(s[j]+g <= t[j] for j in range(k) if j != i) for s in L)}
        possible = advance(D, ready, h)
        second = {v for v in possible if not any(y[i]+g <= v[i]
                  and omit(y, i) == omit(v, i) for y in possible)}
        first = L - ready
        labels = {(t[0] % g, t[i], *(t[j]-t[0] for j in range(1, k) if j != i))
                  for t in first}
        assert len(first) == len(labels) <= g*r**(k-1)
        assert len(second) == len({(v[i] % g, *omit(v, i)) for v in second}) <= g*r**(k-1)
        removed.update(first | second)
    assert len(removed) <= 2*(k-1)*g*r**(k-1)
    return set(D) - removed


def omit(x, i):
    return x[:i]+x[i+1:]


def choose(all_rows, D, B, k):
    reached = set(all_rows)
    H = {t: 0 for t in reached}
    for h in range(k-1):
        marked = {t for t in D if t in reached and h in B[t]}
        reached = advance(all_rows, marked, h)
        H.update({u: h+1 for u in reached})
    assert all(H[t] not in B[t] for t in D)
    return H


def arrows(x, H):
    k = len(x)-1
    p = [H[omit(x, i)] for i in range(k+1)]
    for i, j in combinations(range(k+1), 2):
        if p[i] < p[j]:
            assert i < p[j] <= j
            if p[j] == j:
                assert p[j+1] >= j
    f = [h+(i <= h) for i, h in enumerate(p)]
    for i in range(k+1):
        assert x[f[i]] == omit(x, i)[p[i]] and f[i] != i
        v = i
        for _ in range(k):
            v = f[v]
        assert f[f[v]] == v
    return tuple(f)


def solve(f, G):
    """Each gate is (0,0), (1,0) or (1,1)."""
    v = [G[i][G[j][0]] if i < j else G[i][G[j][G[i][0]]] for i, j in enumerate(f)]
    for _ in f:
        v = [g[v[j]] for g, j in zip(G, f)]
    assert all(v[i] == G[i][v[j]] for i, j in enumerate(f))
    return v


def test_selection(stats):
    rng, maps = Random(28921), set()
    for k in (2, 3):
        r = 4
        rows = list(combinations(range(r), k))
        for a in range(1 << (k*len(rows))):
            B = {t: {j for j in range(k) if a >> (k*i+j) & 1} for i, t in enumerate(rows)}
            stats['patterns'] += 1
            for g in (0, 1, 2):
                if live(rows, B, k, g)[-1]:
                    continue
                D = rows if not g else thin(rows, B, k, g, r)
                assert not live(D, B, k, 0)[-1]
                H = choose(rows, D, B, k)
                maps.update(arrows(x, H) for x in combinations(range(r), k+1))
                stats['clear' if not g else 'thinned'] += 1
    for k in range(2, 7):
        r = k+3
        rows = list(combinations(range(r), k))
        for it in range(30):
            D = {t for t in rows if rng.randrange(4)}
            B = {t: {j for j in range(k) if rng.randrange(2)} for t in D}
            g = 1+it % 2
            for t in live(D, B, k, g)[-1]:
                B[t].remove(k-1)
            kept = thin(D, B, k, g, r)
            assert not live(kept, B, k, 0)[-1]
            H = choose(rows, kept, B, k)
            for x in combinations(range(r), k+1):
                f = arrows(x, H)
                solve(f, [rng.choice(((0, 0), (1, 0), (1, 1))) for _ in f])
                stats['random_systems'] += 1
        for g in (1, 2, 3):
            D = {t for t in rows if t[0] < g}
            B = {t: set(range(k)) for t in D}
            assert len(D) == comb(r, k) - comb(r-g, k)
            assert not live(D, B, k, g)[-1] and not thin(D, B, k, g, r)
    for f in sorted(maps):
        for G in product(((0, 0), (1, 0), (1, 1)), repeat=len(f)):
            solve(f, G)
            stats['gate_systems'] += 1
    stats['maps'] = len(maps)


def wide(t):
    return all(a+2 <= b for a, b in zip(t, t[1:]))


def test_route(stats):
    for k, r in ((2, 11), (3, 14), (4, 16), (5, 18)):
        rows = [t for t in combinations(range(r), k) if wide(t)]
        for t, u in combinations(rows, 2):
            if any(x+k > y for x, y in zip(t, u)):
                continue
            route = [tuple(t[i]+p if i < k-p else u[i]-(k-p) for i in range(k))
                     for p in range(k+1)]
            assert route[0] == t and route[-1] == u and all(map(wide, route))
            for x, y in zip(route, route[1:]):
                assert all(a < b for a, b in zip(x, y))
                assert all(a < b for a, b in zip(y, x[1:]))
            for j in range(1, k):
                s = u[j-1]
                if s < t[j]:
                    assert all(z[j-1] <= s < z[j] for z in route)
                    stats['routes'] += 1

def stretch(z):
    """Insert z additional levels at each of the eight unused internal boundaries."""
    assert z >= 1
    m, starts, slots, bits = DATA[2]

    def lift(x):
        return x + z*min(8, (x-1)//4)

    M = lift(m)
    tests = [(c, lift(u)) for c, u in (map(int, p.split(':')) for p in bits.split())]
    used = set(tests)
    tests.extend((c, u) for c in range(1, 5) for u in range(1, M) if (c, u) not in used)
    return (M, [tuple(map(lift, t)) for t in starts], slots,
            ' '.join(f'{c}:{u}' for c, u in tests))


def test_plane(stats, save):
    out = []
    for case, (m, starts, slots, bits) in enumerate(DATA + [stretch(1)]):
        tests = [tuple(map(int, p.split(':'))) for p in bits.split()]
        T, pts, U, C, rows = make_case(m, starts, [s+1 for s in slots], tests)
        n = len(T)
        assert n == (66, 66, 129, 122, 153)[case]
        endpoints = ({(0, 50): 4, (0, 113): 4, (0, 152): 3, (51, 113): 4,
                      (51, 152): 4, (93, 152): 4} if case == 4 else None)
        turn = check_geometry(pts, U, C, stats, (m, 5, m+2), endpoints)
        tails, spans, cuts = [], [], []
        for A, h, (p, R, F) in zip(starts, slots, rows):
            assert len(p) == m and all(i < j for i, j in zip(p, p[1:]))
            assert all(turn[i, j, z] for i, j, z in zip(p, p[1:], p[2:]))
            assert R[3] == p[0] and F[0] == p[-1] and max(R) < min(F)
            assert T[p[0]] == (1, *A)
            b = tuple(a+2*(h == j) for j, a in enumerate(A))
            assert T[p[-1]] == (*b, m)
            tails.append(b)
            span = []
            for j in range(3):
                for rail, c in ((R, j+1), (F, j)):
                    assert rail[j+1] < rail[j]
                    assert [y-x for x, y in zip(T[rail[j+1]], T[rail[j]])] == [
                        int(i == c) for i in range(4)]
                v = [T[x][j+1] for x in R] + [T[x][j] for x in F]
                assert max(v)-min(v) == 2
                span.append((min(v), max(v)))
            assert 1 < span[0][0] and span[-1][1] < m
            assert all(x[1] < y[0] for x, y in zip(span, span[1:]))
            spans.append(span)
            cuts.append(tuple(U[R[j]][F[j]] for j in (1, 2)))
        if case != 3:
            for i in range(len(starts)-1):
                assert all(x < y for x, y in zip(starts[i], starts[i+1]))
                assert all(x < y for x, y in zip(tails[i], tails[i+1]))
                assert all(x <= y+1 for x, y in zip(tails[i], starts[i+1]))
                assert spans[i+1][i][1] < spans[i][i+1][0]
                assert rows[i][0][0] < rows[i+1][0][0] and rows[i][0][-1] < rows[i+1][0][-1]
        if case < 2:
            assert spans[1][0][1] == 9 < spans[0][1][0]
            assert spans[1][1][1] >= spans[0][2][0]
            assert cuts[0][0] > 9 >= cuts[1][0]
            assert (cuts[0][0], cuts[1][0]) == ((17, 7), (16, 2))[case]
        elif case == 4:
            assert spans == [[(5*i+2, 5*i+4) for i in t]
                             for t in [(0, 3, 4), (1, 5, 7), (2, 6, 8)]]
            for a in range(5, 45, 5):
                assert sum(U[i][j] == a for i, j in combinations(range(n), 2)) == 3
                for p, _, _ in rows:
                    assert U[p[a-1]][p[a]] == a
        else:
            blocks = [tuple((a-2)//4 for a, _ in span) for span in spans]
            assert all(span == [(4*i+2, 4*i+4) for i in t] for span, t in zip(spans, blocks))
            if case == 2:
                assert blocks == [(0, 3, 4), (1, 5, 7), (2, 6, 8)]
                assert all(follows(blocks[h], blocks[h+1], h, 1) for h in (0, 1))
                assert all(s != h for h, s in enumerate(slots))
                assert not wide(blocks[0])
                for a in range(5, 37, 4):
                    assert [sum(t.count(a) for t in T), sum(a in t for t in T)] == [3, 3]
                    assert all(a in T[p[a-1]] for p, _, _ in rows)
                    assert len({p[a-1] for p, _, _ in rows}) == 3
            else:
                assert blocks == [t for t in combinations(range(6), 3) if wide(t)]
        for i, (t, (x, y)) in enumerate(zip(T, pts)):
            refs = [f'{name}{r}[{rail.index(i)}]' for r, row in enumerate(rows)
                    for name, rail in zip('PRF', row) if i in rail]
            out.append([case, i, *t, x, y, ' '.join(refs)])
        stats['points'] += n
    if save:
        with open(save, 'w', encoding='utf-8', newline='') as f:
            w = csv.writer(f, lineterminator='\n')
            w.writerow(['case', 'point', 't1', 't2', 't3', 't4', 'x', 'y', 'roles'])
            w.writerows(out)


def bound(m, d, q, r, g=None):
    """Conditional finite bound. g=k for full support of wide tuples."""
    k = d-1
    if g is None:
        g = k
    assert k >= 2 and 1 <= q <= k <= r and q*r <= m-q and g >= 1
    K = (m-q+r-1)//r
    R = comb(m+d-3, d-2)
    E = (k-1)*(2*g+1)*r**(k-1)
    return (comb(m+d-q-1, d) + (comb(d, 2)*q*q*(r+1)**2+2*q*k*r+q*(k-1)*K)*R
            + r*comb(q*r+2, 2)*comb(m-q, d-2) + q*K**k*E)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--test', action='store_true')
    parser.add_argument('--save', help='optional CSV of integer coordinates and rows')
    args = parser.parse_args()
    if not __debug__:
        parser.error('Enable assertions by running without -O.')
    stats = Counter()
    test_selection(stats)
    test_route(stats)
    test_plane(stats, args.save)
    for d in range(3, 9):
        for q in range(1, d):
            for r in (10, 100, 1000, 10000):
                m = r**4
                p = (bound(m, d, q, r)-comb(m+d-q-1, d))*r
                assert p > 0 and p < 10000*m**(d-1)
                stats['estimates'] += 1
    print('OK', dict(stats))


if __name__ == '__main__':
    main()
