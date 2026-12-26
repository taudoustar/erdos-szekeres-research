"""检验《饱和前段》里的分层构造。只需 Python 3.9+。
python prefix_check.py
python prefix_check.py 5 3
位置参数为 m,d，建议 m+d 不超过 10，计算量随总点数的立方增长。
"""

from argparse import ArgumentParser
from itertools import combinations, combinations_with_replacement
from math import comb

from convex_check import lower_example, max_convex, turn


def ranks(points, d):
    """c[a][b] 是从 ab 开始的最长帽的边数。u[a][b] 是到 ab 结束的最长杯的边数。"""
    n = len(points)
    assert all(x[0] < y[0] for x, y in zip(points, points[1:]))
    c = [[0] * n for _ in points]
    u = [[0] * n for _ in points]
    for a in range(n - 1, -1, -1):
        for b in range(a + 1, n):
            c[a][b] = 1 + max(
                (
                    c[b][f]
                    for f in range(b + 1, n)
                    if turn(points[a], points[b], points[f]) < 0
                ),
                default=0,
            )
    for b in range(n):
        for a in range(b):
            u[a][b] = 1 + max(
                (
                    u[f][a]
                    for f in range(a)
                    if turn(points[f], points[a], points[b]) > 0
                ),
                default=0,
            )
    labels = []
    for b in range(n):
        labels.append(
            tuple(
                1 + max((u[a][b] for a in range(b) if c[a][b] <= i), default=0)
                for i in range(1, d + 1)
            )
        )
    return u, c, labels


def check(m, d):
    assert m >= 3 and d >= 2
    h, n = m - 1, m + d - 1
    q = n - 2
    offset = sum(comb(q, i) for i in range(h - 2))
    cut = comb(q + 1, d)
    bound = cut + comb(q, d - 2)
    p = lower_example(n)[offset : offset + bound]
    assert bound == sum(comb(q, i) for i in (d - 2, d - 1, d))
    assert len(p) == bound
    u, c, t = ranks(p, d)
    assert len(max_convex(p)) == n - 1
    assert max(map(max, u)) == h and max(map(max, c)) == d
    assert set(t[:cut]) == set(combinations_with_replacement(range(1, h + 1), d))
    assert all(t[v][-1] == m for v in range(cut, bound))
    assert all(
        t[a][c[a][b] - 1] < t[b][c[a][b] - 1] for a, b in combinations(range(bound), 2)
    )

    def hat(start):
        return 1 + max((max(row) for row in c[start:]), default=0)

    assert hat(cut) == d - 1
    assert hat(cut - 1) == d
    print(
        f"m={m} d={d} n={n}  {cut}+{bound-cut}={bound}  后段最大帽点数 {hat(cut)}，前段少取末点后为 {hat(cut-1)}"
    )


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("params", type=int, nargs="*")
    args = parser.parse_args()
    if args.params:
        if len(args.params) != 2:
            parser.error("应给出 m 和 d 两个整数")
        check(*args.params)
    else:
        for n in range(4, 9):
            for m in range(3, n):
                check(m, n + 1 - m)
