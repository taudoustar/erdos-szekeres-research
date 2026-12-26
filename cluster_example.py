"""复核《点簇递推》第 7 节。需要同目录的 convex_check.py 与 cyclic_labels.py。

python cluster_example.py
python cluster_example.py --save clusters32.csv --brute
"""
from argparse import ArgumentParser
from csv import writer
from itertools import combinations
from math import comb

from convex_check import turn, hull, max_convex
from cyclic_labels import lengths, solve

P = list(enumerate([0, 4, 10, 19, 29, 41, 22, 26, 31, 9, 0]))
X = [0, 0, 0, 0, 0, 0, 1, 1, 2, 3, 0]
Y = [0, 4, 3, 2, 1, 0, 3, 2, 1, 2, 1]
K = 6


def check_base():
    n = len(P)
    U, D, _ = lengths(P)
    s = [[u+d for u, d in zip(a, b)] for a, b in zip(U, D)]
    # 用所有子集的凸包独立重算每个 s_ij。
    table = [[0]*n for _ in P]
    for k in range(2, n+1):
        for I in combinations(range(n), k):
            if len(hull([P[t] for t in I])) == k:
                table[I[0]][I[-1]] = k
    assert table == s
    assert max(x+y for x, y in zip(X, Y)) <= K
    assert max(X[i]+Y[j]+s[i][j] for i, j in combinations(range(n), 2)) == K
    H = max(s[i][z]+s[z][j]-s[i][j] for i, z, j in combinations(range(n), 3))
    assert H == K
    assert X[5] == Y[5] == 0 and X[0]+s[0][5] == s[5][10]+Y[10] == K
    assert (U[8][10], D[0][10], U[0][8], D[8][8]) == (2, 4, 3, 0)
    assert solve(U, D, K, X, Y)[0] is None
    print("中心数", n, "H =", H, "第 5 号中心的两个零均不能增加")
    return ([sum(comb(K-1, i) for i in range(X[0]+1))]
            + [comb(x+y, x) for x, y in zip(X[1:-1], Y[1:-1])]
            + [sum(comb(K-1, i) for i in range(Y[-1]+1))])


def make_cluster(i):
    """本例末簇是一个六点帽。一般的内部簇固定二进制串中 1 的个数。"""
    if i == 0:
        return [(0, 0)]
    if i == len(P)-1:
        return [(t, -t*t) for t in range(6)]
    choices = combinations(range(X[i]+Y[i]), X[i])
    return sorted((sum(4**h for h in A), sum(16**h for h in A)) for A in choices)


def expand():
    M = 10**8
    blocks = []
    for i, (x, y) in enumerate(P):
        block = [(M*x+t, M*y+40*t+v) for t, v in make_cluster(i)]
        blocks.append(block)
    rows = [(i, p) for i, group in enumerate(blocks) for p in group]
    points = [p for _, p in rows]
    assert all(a[0] < b[0] for a, b in zip(points, points[1:]))
    for (i, a), (j, b), (k, c) in combinations(rows, 3):
        v = turn(a, b, c)
        assert v
        if i < j < k:
            assert v*turn(P[i], P[j], P[k]) > 0
        elif i == j < k:
            assert v < 0
        elif i < j == k:
            assert v > 0
    return points, [len(b) for b in blocks]


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--save")
    parser.add_argument("--brute", action="store_true")
    args = parser.parse_args()
    weights = check_base()
    pts, sizes = expand()
    assert sizes == weights and sum(weights) == len(pts) == 32
    witness = max_convex(pts)
    assert len(witness) == K
    print("各簇点数", sizes, "合计", len(pts), "最大凸集", len(witness))
    U, D, _ = lengths(pts)
    print("展开后的点集满足主文原格路条件", solve(U, D, K)[0] is not None)
    if args.save:
        with open(args.save, "w", newline="", encoding="utf-8") as f:
            w = writer(f)
            w.writerow(["x", "y"])
            w.writerows(pts)
    if args.brute:
        bad = sum(len(hull(V)) == K+1 for V in combinations(pts, K+1))
        if bad:
            raise ValueError(f"检测到 {bad} 个凸七边形")
        print("凸包法穷举", comb(len(pts), K+1), "组，凸七边形数", bad)


if __name__ == "__main__":
    main()
