"""《递归分簇》中的精确构造和有序分组检验。只用同目录 Python 文件与标准库。

python cluster_tree.py
python cluster_tree.py --inspect clusters32.csv
python cluster_tree.py --construct 8 4 5 --save example.csv
"""
import argparse
import csv
from functools import lru_cache
from itertools import combinations
from math import comb
from pathlib import Path

from convex_check import turn
from cyclic_labels import lengths


def target(m, p, q):
    return sum(comb(m, j) for j in range(m-q, p+1))


def join(A, B):
    """两组内部横坐标均为连续整数。右组按整数平移，令跨组斜率严格最大。"""
    h = max(y for _, y in A+B)
    shift = h + (len(A)+len(B))*(h+1)
    return A+[(x+len(A), y+shift) for x, y in B]


def construct(n, p, q):
    m = n-2
    if not (m >= 1 and 0 <= p <= m and 0 <= q <= m and p+q >= m):
        raise ValueError("需要 n≥3、0≤p,q≤n−2 且 p+q≥n−2")

    def box(a, b):
        if not a or not b:
            return [(0, 0)]
        return join(box(a-1, b), box(a, b-1))

    def levels(lo, hi):
        if lo == hi:
            return box(lo, m-lo)
        t = (lo+hi)//2
        return join(levels(lo, t), levels(t+1, hi))

    return levels(m-q, p)


def measure(P):
    if len(P) == 1:
        return 0, 0, 1
    U, D, _ = lengths(P)
    p = max(map(max, U))
    q = max(map(max, D))
    k = max((U[i][j]+D[i][j] for i, j in combinations(range(len(P)), 2)), default=1)
    return p, q, k


def tree(P, top=False, cap=18):
    """返回分组树，或在给定横坐标顺序下找不到这种分组时返回 None。

    top 为 True 时，只在最外一层允许各组自行选择正负符号，且允许 20 组。
    叶子是点号。内部结点的每项为 (这一组的重复符号、这一组的子树)。
    """
    n = len(P)
    if not n or any(P[i][0] >= P[i+1][0] for i in range(n-1)):
        raise ValueError("点集须非空且横坐标严格递增")
    signs = {}
    for i, j, k in combinations(range(n), 3):
        t = turn(P[i], P[j], P[k])
        if not t:
            raise ValueError("有三点共线")
        signs[i, j, k] = 1 if t > 0 else -1

    @lru_cache(None)
    def allowed(l, r, i, j):
        # [i,j) 是父区间 [l,r) 中的候选儿子，返回允许的重复符号。
        if j == i+1:
            return (1, -1)
        if (i, j) == (l, r):
            return ()
        outside = [*range(l, i), *range(j, r)]
        color = signs[i, i+1, j] if j < r else -signs[l, i, i+1]
        for a, b in combinations(range(i, j), 2):
            for u in outside:
                if (signs[a, b, u] if u >= j else -signs[u, a, b]) != color:
                    return ()
        # 在区间外的任意两个点看来，整组点可以互相替换。
        for a, b in combinations(outside, 2):
            first = signs[tuple(sorted((i, a, b)))]
            if any(signs[tuple(sorted((h, a, b)))] != first for h in range(i+1, j)):
                return ()
        return (color,)

    @lru_cache(None)
    def rec(l, r, flexible):
        if r == l+1:
            return l
        limit = 20 if flexible else cap
        best = None
        for s in ((0,) if flexible else (1, -1)):
            part = {l: ()}
            for i in range(l, r):
                if i not in part or len(part[i]) >= limit:
                    continue
                for j in range(i+1, r+1):
                    if j in part and len(part[j]) <= len(part[i])+1:
                        continue
                    colors = allowed(l, r, i, j)
                    if not colors or (s and s not in colors):
                        continue
                    sub = rec(i, j, False)
                    if sub is not None:
                        part[j] = part[i]+((s or colors[0], sub),)
            if r in part and (best is None or len(part[r]) < len(best)):
                best = part[r]
        return best

    return rec(0, n, top)


def stats(T):
    if isinstance(T, int):
        return 1, 0, 0
    if T is None:
        return None
    rows = [stats(sub) for _, sub in T]
    return sum(r[0] for r in rows), 1+max(r[1] for r in rows), max(len(T), max(r[2] for r in rows))


def read(path):
    with open(path, newline="", encoding="utf-8-sig") as file:
        rows = [r for r in csv.reader(file) if r]
    if rows and [x.lower() for x in rows[0]] == ["x", "y"]:
        rows = rows[1:]
    return sorted((int(a), int(b)) for a, b in rows)


def trials():
    total = 0
    for n in range(3, 10):
        m = n-2
        for p in range(m+1):
            for q in range(m-p, m+1):
                P = construct(n, p, q)
                a, b, k = measure(P)
                assert len(P) == target(m, p, q)
                assert a <= p and b <= q and k < n
                if n <= 6:
                    assert tree(P, cap=2) is not None
                total += 1
    print("通过全部参数组", total, "组")
    P = read(Path(__file__).with_name("clusters32.csv"))
    print("11 个中心的例子，树的点数、深度和最大分支数", stats(tree(P)))
    assert tree(P) is not None
    R = sorted((x+y, y) for x, y in P)
    assert tree(R, top=True) is None
    assert measure(P)[-1] == measure(R)[-1] == 6
    print("剪切 x'=x+y 后，固定顺序检验未通过，最大凸集大小仍为 6")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--inspect")
    group.add_argument("--construct", nargs=3, type=int, metavar=("n", "p", "q"))
    parser.add_argument("--save")
    args = parser.parse_args()
    if args.inspect:
        P = read(args.inspect)
        print("杯和帽的最大边数，最大凸集点数", measure(P))
        for ext in (False, True):
            T = tree(P, top=ext)
            print("最外层是否可分别选符号", ext, "树统计", stats(T), "树", T)
    elif args.construct:
        P = construct(*args.construct)
        print("构造点数", len(P), "杯和帽的最大边数，最大凸集点数", measure(P))
        if args.save:
            with open(args.save, "w", newline="", encoding="utf-8") as stream:
                out = csv.writer(stream)
                out.writerow(["x", "y"])
                out.writerows(P)
    else:
        trials()
