"""Exact-integer checks for 加长配链的精确条数.md. Python 3.10+, no packages."""
from argparse import ArgumentParser
from itertools import combinations
from math import comb


def guarantee(m, n, a):
    return max(0, n - comb(m, 2) - comb(a + 2, 2) + (n == comb(m + 1, 2)))


def example(m, n, a):
    """Return a list of integer points in increasing x order and the associated cells."""
    assert m >= 2 and 0 <= n <= comb(m + 1, 2) and a >= 0
    e = n - comb(m, 2)
    b, marks = int(e < m), []
    for i in range(a):
        b += a - i
        marks.append(b)
    cells = [(x, y) for x in range(1, m) for y in range(x, m)][:n]
    cells += [(0, s) for s in range(e)]
    cells.sort(key=lambda p: (sum(p), sum(j <= p[0] for j in marks), -p[0]))
    indices = sorted(range(n), key=lambda i: (cells[i][1] - cells[i][0], -i))
    rank = {i: h for h, i in enumerate(indices)}
    return [(i + 1, (n + 1) ** rank[i]) for i in range(n)], cells


def turn(p, q, r):
    return (q[1] - p[1]) * (r[0] - p[0]) - (r[1] - p[1]) * (q[0] - p[0])


def max_family(P, m, a):
    """Find the exact maximum by oriented triples and DP, without using the grid."""
    n = len(P)
    prev = [[[] for _ in P] for _ in P]
    caps = [[2] * n for _ in P]
    for i, j, k in combinations(range(n), 3):
        det = turn(P[i], P[j], P[k])
        assert det
        if det < 0:
            prev[j][k].append(i)
        else:
            caps[j][k] = max(caps[j][k], caps[i][j] + 1)
            assert caps[j][k] < 4
    # A[s][t] is the largest point count of a cup from s to t.
    A = [[0] * n for _ in P]
    for s in range(n):
        A[s][s] = 1
        dp = [[0] * n for _ in P]
        for t in range(s + 1, n):
            A[s][t] = dp[s][t] = 2
            for j in range(s + 1, t):
                l = max((dp[i][j] for i in prev[j][t]), default=0)
                if l:
                    dp[j][t] = l + 1
                    A[s][t] = max(A[s][t], l + 1)
            assert A[s][t] <= m
    tail = [max(row) for row in A]
    head = [max(col) for col in zip(*A)]
    pairs = [(i, j) for i, j in combinations(range(n), 2)
             if A[i][j] == m and head[i] + tail[j] >= m + 1 + a]
    # Fix the first end. All later starts must be no larger than that end.
    best = 0
    for p, q in pairs:
        F = {(p, q): 1}
        for x, y in pairs:
            if p < x <= q < y:
                F[x, y] = max(v for (u, w), v in F.items() if u < x and w < y) + 1
        best = max(best, max(F.values()))
    return best


def check_full(m, options, mask):
    """Every ambiguous pair (x,y+1),(x+1,y) supplies at least one decrease."""
    red = {p for h, p in enumerate(options) if mask >> h & 1}

    def paths(s, quota):
        q = [s]
        for i in range(m - 1):
            j = q[i]
            drop = ((i + 1 < j and (i, j - 1) in red)
                    or (0 < j <= i and (j - 1, i) not in red))
            q.append(j - int(drop and s - j < quota))
        return q

    traces = [paths(s, m) for s in range(m)]
    losses = [s - q[-1] for s, q in enumerate(traces)]
    for p, q in zip(traces, traces[1:]):
        assert all(i <= j for i, j in zip(p, q))
    for a in range(m + 1):
        groups = {}
        count = 0
        for s, w in enumerate(losses):
            if w >= a:
                assert paths(s, a)[-1] == s - a
                count += 1
            else:
                groups.setdefault(traces[s][-1], []).append(s)
        assert count >= guarantee(m, comb(m + 1, 2), a)
        if not groups:
            continue
        reps = [g[0] for g in groups.values()]
        assert all(len(g) <= a - losses[g[0]] for g in groups.values())
        charged = set()
        for i, j in combinations(reps[1:], 2):
            p, q = traces[i], traces[j]
            assert all(h < k for h, k in zip(p, q))
            x = 0
            while p[q[x] - 1] - 1 != x:
                assert x < p[q[x] - 1] - 1 < m
                x = p[q[x] - 1] - 1
            y = q[x] - 1
            assert 0 <= x < y < m - 1
            u, z = (j, x) if (x, y) in red else (i, y)
            assert traces[u][z] == traces[u][z + 1] + 1
            assert (u, z) not in charged
            charged.add((u, z))
        assert len(charged) <= sum(losses[s] for s in reps)


def main():
    ap = ArgumentParser()
    ap.add_argument('--plane', type=int, default=10)
    ap.add_argument('--full', type=int, default=7)
    args = ap.parse_args()
    if not __debug__:
        raise SystemExit('Assertions must be enabled.')
    count = 0
    for m in range(2, args.plane + 1):
        for n in range(max(0, comb(m, 2) - 1), comb(m + 1, 2) + 1):
            for a in range(m + 1):
                points, _ = example(m, n, a)
                got = max_family(points, m, a)
                assert got == guarantee(m, n, a), (m, n, a, got)
                count += 1
    print(f'Plane: {count} integer examples, largest m = {args.plane}', flush=True)
    total = 0
    for m in range(2, args.full + 1):
        options = list(combinations(range(m - 1), 2))
        for mask in range(1 << len(options)):
            check_full(m, options, mask)
            total += 1
    print(f'Full triangles: {total} assignments, largest m = {args.full}')


if __name__ == '__main__':
    main()
