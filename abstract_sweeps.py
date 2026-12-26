"""四点条件、抽象斜率及两次交换的有限复核，无第三方依赖。
正常运行 python abstract_sweeps.py 会检查全部至多七点的符号表。
"""

from itertools import combinations
from functools import cmp_to_key
from collections import defaultdict
import argparse


def all_signs(n):
    s = {}

    def grow(t):
        if t == n:
            yield s
            return
        J = list(combinations(range(t), 2))

        def choose(q):
            if q == len(J):
                yield from grow(t + 1)
                return
            j, k = J[q]
            for z in (-1, 1):
                for i in range(j):
                    a, b, c = s[i, j, k], s[i, j, t], s[i, k, t]
                    if (a != b) + (b != c) + (c != z) > 1:
                        break
                else:
                    s[j, k, t] = z
                    yield from choose(q + 1)

        yield from choose(0)

    return grow(0)


def slope_order(n, sign):
    seq = []
    for a in range(n - 2, -1, -1):

        def cmp(i, j):
            if i == j:
                return 0
            return -sign[a, i, j] if i < j else sign[a, j, i]

        incident = sorted(range(a + 1, n), key=cmp_to_key(cmp))
        seq = (
            [e for e in seq if sign[a, e[0], e[1]] < 0]
            + [(a, j) for j in incident]
            + [e for e in seq if sign[a, e[0], e[1]] > 0]
        )
    rank = {e: i for i, e in enumerate(seq)}
    for i, j, k in combinations(range(n), 3):
        x, y, z = rank[i, j], rank[i, k], rank[j, k]
        assert x < y < z if sign[i, j, k] > 0 else x > y > z
    return seq, rank


def sweep(n, seq, theta):
    # z 的最终最大值是 U。最后处理的边允许等于当前斜率。
    z = [0] * n
    snapshot = {}
    for i, j in seq:
        z[j] = max(z[j], z[i] + 1)
        snapshot[i, j] = z[i], z[j]
    U = max(z)
    y = {e: (U - u, U - v) for e, (u, v) in snapshot.items()}
    exchange = {}
    rev = [0] * n
    for h in range(U + 1):
        for u, v in seq:
            if y[u, v][0] != h:
                continue
            rev[u] |= 1 << v
            for i in range(u + 1, v):
                if theta[u, i] < theta[u, v]:
                    rev[i] |= 1 << v
        for i in reversed(range(n)):
            for j in range(i + 1, n):
                if rev[i] >> j & 1:
                    rev[i] |= rev[j]
        order = sorted(
            range(n),
            key=lambda i: i
            + rev[i].bit_count()
            - sum(rev[j] >> i & 1 for j in range(i)),
        )
        pos = [order.index(i) for i in range(n)]
        for i, j in seq:
            assert (pos[i] > pos[j]) == bool(rev[i] >> j & 1)
            if pos[i] > pos[j]:
                assert y[i, j][1] < h
                exchange.setdefault((i, j), h)
            else:
                assert y[i, j][0] > h
    assert len(exchange) == len(seq)
    return U, y, exchange


def check(n, sign):
    seq, theta = slope_order(n, sign)
    U, Y, R = sweep(n, seq, theta)
    A, Z, W = sweep(n, list(reversed(seq)), {e: -t for e, t in theta.items()})
    colors = defaultdict(set)
    for i, j in seq:
        x1, x2 = (A - u for u in Z[i, j])
        y1, y2 = Y[i, j]
        k = A - W[i, j]
        assert y2 < R[i, j] <= y1 and x1 <= k < x2
        colors[(x1, y1), (x2, y2)].add((i, j))

    # 一个颜色的左右各端可按顶点间的交换行相对于标记行来排序。
    def indices(side, m):
        S = sorted(side)
        t = m[1]
        pos = {i: 0 for i in S}
        for i, j in combinations(S, 2):
            pos[i if R[i, j] <= t else j] += 1
        assert sorted(pos.values()) == list(range(len(side)))
        return pos

    for (M, N), red in colors.items():
        if len(red) < 4:
            continue
        left, right = {i for i, j in red}, {j for i, j in red}
        rows = indices(left, M)
        cols = indices(right, N)
        # 只检验左点严格在右点之前的两块。
        for i in left:
            vals = [cols[j] for a, j in red if a == i]
            for j in right:
                if i >= j or (i, j) in red or not min(vals) < cols[j] < max(vals):
                    continue
                lo = [rows[a] for a, b in red if b == j and a < j]
                assert not min(lo) < rows[i] < max(lo)
    return len(colors)


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("n", nargs="?", type=int, default=7)
    for n in range(2, p.parse_args().n + 1):
        count = colors = 0
        for s in all_signs(n):
            colors += check(n, s)
            count += 1
        print(n, count, colors, flush=True)
