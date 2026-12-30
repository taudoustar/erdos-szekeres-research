"""Integer certificates and a finite obstruction for 相邻两行的分界传递.md.

Python 3.10+, standard library. The longest chains are computed directly from
integer determinants, independently of the priority rule used to find the data.
"""
import argparse
import csv
from collections import Counter
from itertools import combinations, product

PRIORITIES = (
    "2:2 4:11 2:3 3:8 1:5 3:7 2:4 1:4 3:10 2:6 2:8 3:12 4:12 3:9 2:5 4:13 1:3 1:1 3:11 4:14 2:7 1:2",
    "3:6 2:9 4:11 1:4 3:7 3:8 3:9 3:10 2:8 2:6 4:13 2:5 2:3 4:12 1:3 2:7 1:2 1:1 3:11 4:14 3:12 2:4",
    "3:13 2:8 4:10 1:4 3:12 2:7 3:11 3:9 2:4 4:11 4:14 3:7 2:5 3:10 3:8 2:6 4:13 1:3 1:1 2:3 1:2 4:12",
)


def instance(slot):
    """One-based slot and coordinates. Point indices start at zero."""
    tests = [tuple(map(int, pair.split(':'))) for pair in PRIORITIES[slot-1].split()]
    starts = [tuple(2+4*(i-1)+r+int(i != slot) for i in (1, 2, 3)) for r in range(3)]
    case = make_case(15, starts, [slot]*3, tests)
    assert len(case[0]) == 59
    return case


def make_case(m, starts, slots, tests):
    """Realize labelled rows for d=4, q=1. Slots and test columns start at one."""
    assert len(starts) == len(slots)
    labels, rows = set(), []
    for A, slot in zip(starts, slots):
        b = tuple(a+2*(i == slot) for i, a in enumerate(A, 1))
        path = [tuple(sorted((t,) + (A if t <= A[slot-1]+1 else b))) for t in range(1, m+1)]
        labels.update(path)
        R, F = [path[0]], [path[-1]]
        for rail, order, inc in [(R, (3, 2, 1), 1), (F, (0, 1, 2), -1)]:
            for h in order:
                t = list(rail[-1])
                t[h] += inc
                rail.append(tuple(t))
            labels.update(rail)
        rows.append((path, R[::-1], F))

    def bits(t):
        return tuple(t[c-1] > u for c, u in tests)

    T = sorted(labels, key=bits)
    ids = {t: i for i, t in enumerate(T)}
    rows = [tuple([ids[t] for t in rail] for rail in row) for row in rows]
    n = len(T)
    assert all(tuple(sorted(t)) == t and 1 <= t[0] <= t[-1] <= m for t in T)
    U, C, W = ([[0]*n for _ in T] for _ in range(3))
    for x, y in combinations(range(n), 2):
        a, b = bits(T[x]), bits(T[y])
        assert a < b
        rank = next(h for h in range(len(tests)) if a[h] != b[h])
        c, u = tests[rank]
        assert 1 <= c <= 4 and T[x][c-1] <= u < T[y][c-1]
        U[x][y], C[x][y], W[x][y] = u, c, len(tests)-rank
    B = 8*(n+1)**2*(m+1)
    pts = [(0, 0)]
    for i in range(n-1):
        dx = B**W[i][i+1]
        x, y = pts[-1]
        pts.append((x+dx, y+dx*((n+1)*U[i][i+1]-i)))
    return T, pts, U, C, rows


def check_geometry(pts, U, C, stats, expected=(15, 5, 17), endpoints=None):
    n = len(pts)
    assert all(pts[i][0] < pts[i+1][0] for i in range(n-1))
    turn = {}
    for i, j, h in combinations(range(n), 3):
        (x, y), (a, b), (c, e) = pts[i], pts[j], pts[h]
        z = (a-x)*(e-b) - (b-y)*(c-a)
        assert z != 0
        turn[i, j, h] = z > 0
        assert (z > 0) == (U[i][j] < U[j][h])
        assert z > 0 or C[i][j] > C[j][h]
        for D in (U, C):
            assert min(D[i][j], D[j][h]) <= D[i][h] <= max(D[i][j], D[j][h])
    stats['determinants'] += len(turn)
    # For each fixed start, store the maximum number of points for each last edge.
    longest = []
    for sign in (True, False):
        length = [[0]*n for _ in pts]
        for s in range(n-1):
            last = [[0]*n for _ in pts]
            for v in range(s+1, n):
                last[s][v] = 2
                for j in range(s+1, v):
                    for i in range(s, j):
                        if last[i][j] and turn[i, j, v] == sign:
                            last[j][v] = max(last[j][v], last[i][j]+1)
                length[s][v] = max(last[j][v] for j in range(s, v))
        longest.append(length)
    cup, cap = longest
    hull = max(cup[i][j]+cap[i][j]-2 for i, j in combinations(range(n), 2))
    assert (max(map(max, cup)), max(map(max, cap)), hull) == expected
    if endpoints is not None:
        assert {(i, j): cap[i][j] for i, j in combinations(range(n), 2)
                if cup[i][j] == expected[0]} == endpoints
    return turn


def check_rows(slot, T, U, rows, turn, stats):
    n = len(T)
    ranks = []
    for s in range(16):
        rank = [0]*n
        for x, y in combinations(range(n), 2):
            rank[x if U[x][y] <= s else y] += 1
        assert sorted(rank) == list(range(n))
        ranks.append(rank)
    spans = []
    for r, (p, R, F) in enumerate(rows):
        assert len(p) == 15 and all(i < j for i, j in zip(p, p[1:]))
        assert all(turn[i, j, l] for i, j, l in zip(p, p[1:], p[2:]))
        assert R[3] == p[0] and F[0] == p[-1] and T[p[0]][0] == 1 and T[p[-1]][-1] == 15
        assert all(j < i for rail in (R, F) for i, j in zip(rail, rail[1:]))
        assert max(R) < min(F)
        A, b = T[p[0]][1:], T[p[-1]][:-1]
        assert [y-x for x, y in zip(A, b)] == [2*(i == slot) for i in (1, 2, 3)]
        for h in range(1, 4):
            for rail, pos in [(R, h), (F, h-1)]:
                diff = [v-u for u, v in zip(T[rail[h]], T[rail[h-1]])]
                assert diff == [int(a == pos) for a in range(4)]
        span = []
        for h in range(1, 4):
            v = [T[x][h] for x in R] + [T[x][h-1] for x in F]
            assert (min(v), max(v)) == (2+4*(h-1)+r, 4+4*(h-1)+r)
            span.append((min(v), max(v)))
        spans.append(span)
        for h in range(4):
            lo = span[h-1][1] if h else 0
            hi = span[h][0] if h < 3 else 16
            for s in range(lo, hi):
                assert (ranks[s][R[h]] < ranks[s][F[h]]) == (h < slot)
        stats['rows'] += 1

    def common(left, right):
        return all(max(a[h][1] for a in spans[left:right]) <
                   min(a[h+1][0] for a in spans[left:right]) for h in range(2))

    assert not common(0, 3)
    for r in range(2):
        assert common(r, r+2)
        (p, R, F), (v, X, Y) = rows[r:r+2]
        assert p[0] <= v[0] and p[-1] <= v[-1] and max(X) < min(F)
        for h in range(1, 4):
            assert T[p[0]][h] <= T[v[0]][h] and T[p[-1]][h-1] <= T[v[-1]][h-1]
            assert T[p[-1]][h-1] <= T[v[0]][h]+1
        for h in (1, 2):
            s = spans[r+1][h-1][1]
            assert s < spans[r][h][0]
            rank = ranks[s]
            if rank[R[h]] < rank[F[h]]:
                assert rank[X[h]] < rank[F[h]] and rank[X[h]] < rank[Y[h]]
            stats['transfers'] += 1


def obstruction(stats):
    """Coordinates and names of blocks in this test are zero-based."""
    ts = list(combinations(range(5), 3))
    bad = {(0, 1, 2): {2}, (0, 1, 4): {0, 1}, (0, 2, 3): {1, 2},
           (0, 2, 4): {0}, (1, 2, 3): {1, 2}, (1, 2, 4): {0}, (2, 3, 4): {0, 2}}

    def interlace(a, b):
        return a[0] <= b[0] <= a[1] <= b[1] <= a[2] <= b[2]

    for a, b, c in product(ts, repeat=3):
        if interlace(a, b) and interlace(b, c):
            assert any(i not in bad.get(t, ()) for i, t in enumerate((a, b, c)))
            stats['arrays'] += 1
    options = [[x for i, x in enumerate(t) if i not in bad.get(t, ())] for t in ts]
    for choice in product(*options):
        selected = dict(zip(ts, choice))
        for u in combinations(range(5), 4):
            f = {x: selected[tuple(y for y in u if y != x)] for x in u}
            if any(f[f[f[x]]] == x for x in u):
                break
        else:
            raise AssertionError(selected)
        stats['selections'] += 1


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--test', action='store_true')
    parser.add_argument('--save', help='optional CSV of integer coordinates and rows')
    args = parser.parse_args()
    if not __debug__:
        parser.error('Enable assertions by running without -O.')
    stats, result = Counter(), []
    for j in (1, 2, 3):
        T, pts, U, C, rows = instance(j)
        turn = check_geometry(pts, U, C, stats)
        check_rows(j, T, U, rows, turn, stats)
        for i, (t, (x, y)) in enumerate(zip(T, pts)):
            refs = [f'{name}{r}[{rail.index(i)}]' for r, row in enumerate(rows, 1)
                    for name, rail in zip('PRF', row) if i in rail]
            result.append([j, i, *t, x, y, ' '.join(refs)])
    obstruction(stats)
    assert stats['arrays'] == 159
    if args.save:
        with open(args.save, 'w', encoding='utf-8', newline='') as f:
            w = csv.writer(f, lineterminator='\n')
            w.writerow(['slot', 'point', 't1', 't2', 't3', 't4', 'x', 'y', 'roles'])
            w.writerows(result)
    print('OK', len(result), dict(stats))


if __name__ == '__main__':
    main()
