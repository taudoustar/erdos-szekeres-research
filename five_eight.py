"""《五点与八点》及其分组推论。与 median_ray.py 和 convex_check.py 放在同一目录。
默认做自检。输入 CSV 的点为互异整数坐标，要求无三点共线。
python -B five_eight.py 7 points32.csv --eight
python -B five_eight.py 8 points32.csv --limit 18
"""

from argparse import ArgumentParser
from collections import Counter
from csv import reader
from functools import cmp_to_key
from itertools import combinations
from random import Random
from convex_check import turn, hull, lower_example
from median_ray import size, sub, inside, find4, find6, find9, median_pair, loss
import median_ray


def oriented(A):
    return all(turn(a, b, c) > 0 for a, b, c in zip(A, A[1:], A[2:]))


def has4(F):
    return any(oriented(Q) for Q in combinations(F, 4))


def chain_or_five(S):
    """按给定方向依次做三点拼接。返回 (长杯,None) 或 (None,不含四点杯的五元组)。"""
    k = 2 + (len(S) - 2) % 3
    A = S[:2]
    if k == 4:
        if not has4(S[:5]):
            return None, S[:5]
        A = next(list(Q) for Q in combinations(S[:4], 3) if oriented(Q))
    for i in range(k, len(S), 3):
        W = A[-2:] + S[i : i + 3]
        if not has4(W):
            return None, W
        if len(A) >= 3:
            F = A[-3:] + S[i : i + 2]
            if not has4(F):
                return None, F
        # 只尝试证明用到的五种拼法
        for j in range(5):
            Q = W[:j] + W[j + 1 :]
            if oriented(A[-4:-2] + Q):
                A = A[:-2] + Q
                break
        else:
            raise AssertionError("三点拼接失败")
    assert oriented(A) and 3 * len(A) >= 2 * len(S)
    return A, None


def shallow(P, I):
    for p in I:
        for q in P:
            if q == p:
                continue
            B = [w for w in P if turn(p, q, w) > 0]
            if not 1 <= len(B) <= 2:
                continue
            A = sub(P, B + [p])
            A.sort(key=cmp_to_key(lambda u, v: -turn(p, u, v)))
            for b in B:
                parts = [[u for u in A if sign * turn(p, b, u) > 0] for sign in (-1, 1)]
                if all(parts):
                    small = min(parts, key=len)
                    if len(small) <= 2:
                        A.remove(small[0])
                    break
            return p, A
    return None, None


def find8(P, counts=None):
    """使用条件 2*len(P) >= 3*size(P)+6。"""

    def hit(key):
        if counts is not None:
            counts[key] += 1

    P = list(P)
    assert len(P) >= 8 and 2 * len(P) >= 3 * size(P) + 6
    if len(P) == 8:
        return P
    H = hull(P)
    I = sub(P, H)
    p, S = shallow(P, I)
    if S is None:
        hit("deep")
        for a, b in combinations(H, 2):
            Q = I + [a, b]
            if size(Q) <= len(Q) - 2:
                R = find6(Q)
                return R + median_pair(R, sub(H, [a, b]))
        raise AssertionError("未找到所需的外层点对")
    assert len(S) >= len(P) - 4 and len(hull(S)) < len(S)
    _, F = chain_or_five(S)
    assert F is not None
    if len(hull(F)) < 5:
        hit("shallow_nonconvex")
        Q = list(F)
    else:
        hit("shallow_convex")
        C = list(F)
        for q in sub(S, F):
            if len(hull(C + [q])) == len(C) + 1:
                C.append(q)
        Q = C + [sub(S, C)[0]]
    R = find6([p] + Q)
    assert p in R
    z = sorted(sub(R, [p]), key=cmp_to_key(lambda u, v: -turn(p, u, v)))[2]
    for x, y in combinations(sub(P, R), 2):
        if inside(hull([x, y, z]), p):
            return R + [x, y]
    raise AssertionError("中位射线缺少两个备用点")


def threshold(s, L):
    if s == 8:
        return (3 * L + 7) // 2
    if s == 10:
        return L + threshold(8, L) - 2
    return median_ray.threshold(s, L)


def take(P, L, s, counts=None):
    assert len(P) >= threshold(s, L)
    P = P[: threshold(s, L)]
    if s == 8:
        return find8(P, counts)
    if s == 10:
        H = hull(P)
        I = sub(P, H)
        d = max(0, threshold(8, L) - len(I))
        assert d <= 2
        for i in range(len(H)):
            D = (H + H)[i : i + d]
            B = sub(H, D)
            if d + sum(not inside(B, q) for q in I) < 8:
                R = find8((I + D)[: threshold(8, L)], counts)
                return R + median_pair(R, B)
        raise AssertionError("未找到可借外层点")
    if s == 4:
        return find4(P)
    if s == 6:
        return find6(P)
    if s == 9:
        return find9(P)
    assert s == 11
    return median_ray.take(P, L, s)


def upper(K):
    return 2 * ((75 * K + (-10 if K in (8, 13, 19) else 1)) // 46)


def plan(K, m):
    t = m - K
    d = 2 * m - 3 * K
    if d <= 0:
        return median_ray.plan(K, m)
    a = max(0, (5 * d + 3 - K) // 4)
    p = (t + d) % 2
    b = d - 2 * a - p
    c = (t - 4 * a - 4 * p - 3 * b) // 2
    return [(10, a), (11, p), (8, b), (6, c)]


def check(K, m):
    cost = need = 0
    for s, j in plan(K, m):
        assert j >= 0
        if j:
            assert 2 * m - 1 - cost - (j - 1) * s >= threshold(s, K + 1), (K, m, s)
            cost += s * j
            need += loss[s] * j
    assert cost <= m and m - need <= K


def half(P, r, counts=None):
    K = r - 2
    assert K >= 3 and 0 < len(P) <= upper(K) and size(P) <= K + 1
    m = (len(P) + 1) // 2
    check(K, m)
    P = list(P[: 2 * m - 1])
    S = []
    for s, a in plan(K, m):
        for _ in range(a):
            Q = take(P, K + 1, s, counts)
            assert len(Q) == s and set(Q) <= set(P) and size(Q) <= s - loss[s]
            P = sub(P, Q)
            S += Q
    S += P[: m - len(S)]
    assert len(S) == m and size(S) <= K
    return S


def triples(k):
    # 每组两端在 y=x^2 上，弦中点再上移 1
    return [
        (x, x * x + (2 if i == 1 else 0))
        for j in range(k)
        for i in range(3)
        for x in [6 * j + i]
    ]


def audit():
    cnt = 0
    for K in range(3, 1201):
        for m in range(K + 1, upper(K) // 2 + 1):
            check(K, m)
            cnt += 1
    print("非平凡参数对", cnt)
    for k in range(3, 17):
        T = triples(k)
        for i, j, h in combinations(range(3 * k), 3):
            assert (turn(T[i], T[j], T[h]) < 0) == (i // 3 == h // 3)
            assert turn(T[i], T[j], T[h]) != 0
        for n in range(5, 3 * k + 1):
            C, F = chain_or_five(T[:n])
            assert F is None and len(C) == (2 * n + 2) // 3
        assert size(T) == 2 * k
        if k <= 4:
            for Q in combinations(T, 8):
                assert size(Q) >= 6
    print("三点组构造和拼接核对通过")
    rng = Random(912799)
    counts = Counter()
    for r in range(5, 17):
        K = r - 2
        P = lower_example(r)
        rng.shuffle(P)
        N = upper(K)
        S = half(P[:N], r, counts)
        print("r", r, "输入", N, "选出", len(S), "最大凸子集", size(S))
        if r >= 7:
            for s in (8, 10):
                Q = take(P, r - 1, s, counts)
                assert len(Q) == s and size(Q) <= s - loss[s]
    for _ in range(120):
        n = rng.randrange(14, 25)
        P = [(i, rng.randrange(-(10**8), 10**8)) for i in range(n)]
        if 2 * n >= 3 * size(P) + 6:
            Q = find8(P, counts)
            assert len(Q) == 8 and size(Q) <= 5
    from math import cos, sin, pi

    def ring(k, r, d):
        return [
            (round(r * cos(d + 2 * pi * i / k)), round(r * sin(d + 2 * pi * i / k)))
            for i in range(k)
        ]

    for k in range(7, 17):
        H = ring(k, 10**7, 0.29)
        I = ring(k, 10**5, 0.617)
        P = H + I
        assert len(hull(P)) == k and shallow(P, I) == (None, None)
        R = find8(P, counts)
        assert len(R) == 8 and size(R) <= 5
    for _ in range(8):
        H = ring(7, 10**7, 0.29)
        I = [
            (rng.randrange(-900000, 900000), rng.randrange(-900000, 900000))
            for _ in range(12)
        ]
        P = H + I
        assert len(hull(P)) == 7 and shallow(P, I) == (None, None)
        R = find8(P, counts)
        assert len(R) == 8 and size(R) <= 5
    print("八点见证各分支", dict(counts))


def main():
    if not __debug__:
        raise RuntimeError("请勿关闭断言")
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("r", type=int, nargs="?")
    ap.add_argument("csv", nargs="?")
    ap.add_argument("--limit", type=int)
    ap.add_argument("--eight", action="store_true")
    args = ap.parse_args()
    if args.r is None:
        return audit()
    if not args.csv:
        ap.error("缺少坐标文件")
    with open(args.csv, encoding="utf-8-sig", newline="") as f:
        P = [tuple(map(int, row)) for row in reader(f) if row and row != ["x", "y"]]
    P = P[: args.limit]
    if size(P) >= args.r:
        ap.error("已有指定边数的凸多边形")
    if args.eight:
        if len(P) < 8 or 2 * len(P) < 3 * size(P) + 6:
            ap.error("未满足八点引理条件")
        Q = find8(P)
    else:
        if len(P) > upper(args.r - 2):
            ap.error("点数超过本文的半数保证范围")
        Q = half(P, args.r)
    print("编号（从1起）", sorted(P.index(q) + 1 for q in Q))
    print("点数", len(Q), "最大凸子集", size(Q))


if __name__ == "__main__":
    main()
