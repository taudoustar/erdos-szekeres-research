"""《中位射线》中的构造，需同目录 convex_check.py。输入为无三点共线的不同整数点。
python -B median_ray.py
python -B median_ray.py 7 points32.csv --limit 16
"""

from argparse import ArgumentParser
from csv import reader
from functools import cmp_to_key
from itertools import combinations
from convex_check import hull, turn, lower_example, max_convex


def size(P):
    return len(max_convex(P))


def sub(P, R):
    D = set(R)
    return [x for x in P if x not in D]


def inside(H, p):
    return all(turn(x, y, p) > 0 for x, y in zip(H, H[1:] + H[:1]))


def find4(P):
    for Q in combinations(P, 4):
        if len(hull(Q)) < 4:
            return list(Q)
    raise ValueError("没有非凸四点组")


def find6(P):
    # 在每轮里删一个使所需删除数仍至少为二的点
    P = list(P)
    while len(P) > 6:
        for i in range(len(P)):
            R = P[:i] + P[i + 1 :]
            if size(R) <= len(R) - 2:
                P = R
                break
        else:
            raise AssertionError("六点见证引理失效")
    assert len(P) == 6 and size(P) <= 4
    return P


def find9(P):
    X = find4(P)
    Q = X + find6(sub(P, X))
    for i in range(10):
        R = Q[:i] + Q[i + 1 :]
        if size(R) <= 6:
            return R
    raise AssertionError("九点见证引理失效")


def median_pair(R, H):
    # H 是按逆时针排的凸多边形。先取安全顶点，按夹角排其余点。
    u = next(x for x in hull(R) if inside(H, x))
    A = sorted(sub(R, [u]), key=cmp_to_key(lambda a, b: -turn(u, a, b)))
    z = A[len(A) // 2]
    # 从 z 向 u 的直线穿过凸包，取沿该方向离开凸包的位置。
    for x, y in zip(H, H[1:] + H[:1]):
        if turn(z, u, x) < 0 < turn(z, u, y):
            return [x, y]
    raise AssertionError("未找到反向射线上的边")


def threshold(s, L):
    return {4: L + 1, 6: L + 2, 8: 2 * L, 9: L + 6, 10: 3 * L - 2, 11: 2 * L + 5}[s]


def take(P, L, s):
    assert len(P) >= threshold(s, L)
    P = P[: threshold(s, L)]
    if s == 4:
        return find4(P)
    if s == 6:
        return find6(P)
    if s == 9:
        return find9(P)
    H = hull(P)
    I = sub(P, H)
    d = max(0, threshold(s - 2, L) - len(I))
    assert d <= 2
    for i in range(len(H)):
        D = (H + H)[i : i + d]
        B = sub(H, D)
        if d + sum(not inside(B, p) for p in I) < s - 2:
            R = take(I + D, L, s - 2)
            return R + median_pair(R, B)
    raise AssertionError("未找到适当的切角")


def plan(K, m):
    t = m - K
    if t <= 0:
        return []
    delta = 2 * t - K
    if delta <= 0:
        if t % 2 == 0:
            return [(6, t // 2)]
        if delta < 0:
            return [(4, 1), (6, (t - 1) // 2)]
        return [(9, 1), (6, (t - 3) // 2)]
    a = (delta + 8) // 10
    p = (t - 3 * delta) % 2
    if delta == 2 and p:
        a = 0
    b = delta - 2 * a
    c = (t - 4 * a - 3 * b - p) // 2
    return [(10, a), (11, p), (8, b - p), (6, c)]


loss = {4: 1, 6: 2, 9: 3, 8: 3, 11: 4, 10: 4}


def check_plan(K, m):
    u = v = 0
    for s, c in plan(K, m):
        assert c >= 0
        if c:
            assert 2 * m - 1 - u - (c - 1) * s >= threshold(s, K + 1), (K, m, s, c)
            u += s * c
            v += loss[s] * c
    assert u <= m and m - v <= K, (K, m, u, v)


def half(P, r):
    K = r - 2
    assert r >= 5 and 0 < len(P) <= 2 * ((101 * K + 7) // 64)
    assert size(P) <= K + 1
    m = (len(P) + 1) // 2
    check_plan(K, m)
    S = []
    P = P[: 2 * m - 1]
    for s, c in plan(K, m):
        for _ in range(c):
            Q = take(P, K + 1, s)
            assert len(Q) == s and size(Q) <= s - loss[s]
            P = sub(P, Q)
            S += Q
    S += P[: m - len(S)]
    assert len(S) == m and size(S) <= K
    return S


def audit():
    u = 0
    for K in range(3, 1201):
        for m in range(K + 1, (101 * K + 7) // 64 + 1):
            check_plan(K, m)
            u += 1
    print("核对非平凡分组参数", u)
    for r in range(5, 11):
        K = r - 2
        P = lower_example(r)
        m = (101 * K + 7) // 64
        Q = half(P[: 2 * m], r)
        print("r", r, "输入", 2 * m, "选出", len(Q), "最大凸子集", size(Q))
    import random

    rng = random.Random(12863)
    counts = {}
    for r in (7, 8, 9):
        L = r - 1
        P = lower_example(r)
        for _ in range(4):
            rng.shuffle(P)
            for s in (6, 8, 9, 10, 11):
                Q = take(P, L, s)
                assert len(Q) == s and size(Q) <= s - loss[s]
                counts[s] = counts.get(s, 0) + 1
    print("各规模见证核对次数", counts)


def main():
    if not __debug__:
        raise RuntimeError("请勿关闭断言")
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("r", type=int, nargs="?")
    ap.add_argument("csv", nargs="?")
    ap.add_argument("--limit", type=int)
    a = ap.parse_args()
    if a.r is None:
        audit()
        return
    if a.csv is None:
        ap.error("需要点坐标文件")
    with open(a.csv, encoding="utf-8-sig", newline="") as f:
        P = [tuple(map(int, row)) for row in reader(f) if row and row != ["x", "y"]]
    P = P[: a.limit]
    if len(P) > 2 * ((101 * (a.r - 2) + 7) // 64):
        ap.error("超出已证点数范围，可指定 --limit 取前若干点")
    S = half(P, a.r)
    print("所选点编号（从1起）", sorted(P.index(p) + 1 for p in S))
    print("点数", len(S), "最大凸子集", size(S))


if __name__ == "__main__":
    main()
