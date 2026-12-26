"""《多色格点引理》第 9–10 节。Python 3.9+，只用标准库。"""
from itertools import combinations, combinations_with_replacement, product
from math import comb
import sys

BASE = """
111000 112110 113111 122211 123211 114222
133211 222222 223222 124222 224222 115332
125332 134431 234421 235321 144433 145423
344411 335331 245431 336221 345431 156421
346221 256421 166422 446221 266422 455333
555333 456323 556333 466333 566333 666333
"""


def check_boolean():
    # 两个参数 00,01,10,11 依次对应四位，参数次序沿循环。
    opts = [f for f in product(range(2), repeat=4)
            if f[0] >= f[1] >= f[3] and f[0] >= f[2] >= f[3]]
    bad = []
    for rule in product(opts, repeat=3):
        if not any(all(z[i] == rule[i][2*z[(i+1) % 3]+z[(i+2) % 3]]
                       for i in range(3)) for z in product(range(2), repeat=3)):
            bad.append(rule)
    assert set(bad) == {((1, 0, 1, 0),)*3, ((1, 1, 0, 0),)*3}


def base():
    t = [tuple(map(int, s[:3])) for s in BASE.split()]
    h = [tuple(map(int, s[3:])) for s in BASE.split()]
    c = {}
    for i, j in combinations(range(len(t)), 2):
        c[i, j] = 1+min(k for k in range(3)
                        if t[i][k] < t[j][k] and
                        (t[i][k]+1 < t[j][k] or h[i][k] <= h[j][k]))
    c[2, 14], c[6, 18] = 3, 2
    return t, h, c


def limits(t, h, m):
    """F(s,t) 为实际尾点的高度最大值，空集为 -1。"""
    F = [[-1]*(m+2) for _ in range(m+2)]
    for x, w in zip(t, h):
        if x[2] == m:
            F[x[0]][x[1]] = w[2]
    for i in range(1, m+2):
        for j in range(1, m+2):
            F[i][j] = max(F[i][j], F[i-1][j], F[i][j-1])
    Q = []
    for x in t:
        Q.append(max(Q[-1] if Q else -1, F[x[1]+1][x[2]+1]))
    return F, Q


def extend(t, h, c, m):
    """旧编号 i 用非负数，新编号用负数暂存，最后重新编号。"""
    F, Q = limits(t, h, m)
    L = max(max(w) for w in h)+1
    nt, nh, key = {}, {}, {}
    for i, (x, w) in enumerate(zip(t, h)):
        nt[i], nh[i], key[i] = tuple(y+1 for y in x), w, (Q[i], 1, i)
    cnt = 0
    for y in range(1, m+1):
        for z in range(y, m+1):
            cnt += 1
            r = F[y][z]
            nt[-cnt], nh[-cnt] = (1, y, z), (r+1, L, L)
            key[-cnt] = (r, 0, y, z)
    seq = sorted(key, key=key.get)
    nc = {}
    for i, j in combinations(range(len(seq)), 2):
        u, v = seq[i], seq[j]
        if u >= 0 and v >= 0:
            assert u < v
            nc[i, j] = c[u, v]
        elif v >= 0:
            nc[i, j] = 1
        else:
            nc[i, j] = 2 if nt[u][1] < nt[v][1] else 3
    return [nt[x] for x in seq], [nh[x] for x in seq], nc


def verify(t, h, c, m):
    n = len(t)
    assert len(set(t)) == n == comb(m+1, 3)+1
    assert t[-1] == (m, m, m) and len(c) == comb(n, 2)
    F, Q = limits(t, h, m)
    for i, x in enumerate(t):
        assert 1 <= x[0] <= x[1] <= x[2] <= m
        for k in (0, 1):
            if x[k] == x[k+1]:
                assert h[i][k] <= h[i][k+1]
        if x[0] == 1:
            assert h[i][0] > Q[i] >= F[x[1]+1][x[2]+1]
    # 从标号单独计算每个点三种最长入杯，按结尾点递增。
    rank = [[1, 1, 1] for _ in t]
    for j in range(n):
        for i in range(j):
            k = c[i, j]-1
            assert 0 <= k < 3 and t[i][k] < t[j][k]
            if t[j][k] == t[i][k]+1:
                assert h[i][k] <= h[j][k]
            for a in range(k, 3):
                rank[j][a] = max(rank[j][a], rank[i][k]+1)
        assert tuple(rank[j]) == t[j]
    # 从标号单独计算最长出帽。best[v][k] 允许首边颜色至多 k。
    best = [[0]*4 for _ in t]
    for i in range(n-1, -1, -1):
        for j in range(i+1, n):
            k = c[i, j]
            w = 1+best[j][k-1]
            assert w == k
            for a in range(k, 4):
                best[i][a] = max(best[i][a], w)
    # 直接复查所有允许的尾首配对。
    ret = 0
    for j, b in enumerate(t):
        if b[2] == m:
            for i, a in enumerate(t):
                if a[0] == 1 and b[0] <= a[1]+1 and b[1] <= a[2]+1:
                    assert h[j][2] < h[i][0]
                    ret += 1
    assert ret
    print("m =", m, "点数", n, "边数", len(c), "返回弧", ret, "通过")


def lift(data, m):
    """第 11 节。把反例的颜色数加 1。"""
    t, h, c = data
    n, d = len(t), len(t[0])
    L = 1+max(max(x) for x in h)
    nt = [(1,)+x for x in t]
    nh = [((w[0] if x[0] == 1 else L),)+w for x, w in zip(t, h)]
    nc = {edge: color+1 for edge, color in c.items()}
    for z in combinations_with_replacement(range(2, m), d+1):
        j = len(nt)
        nt.append(z)
        nh.append((L,)*(d+1))
        for i in range(j):
            nc[i, j] = 1 if i < n else 1+next(
                k for k in range(d+1) if nt[i][k] != z[k])
    return nt, nh, nc


def verify_lift(t, h, c, m):
    n, d = len(t), len(t[0])
    assert n == len(set(t)) == comb(m+d-2, d)+1
    rank = [[1]*d for _ in t]
    best = [[0]*(d+1) for _ in t]
    for j in range(n):
        x = t[j]
        assert tuple(sorted(x)) == x and 1 <= x[0] <= x[-1] <= m
        for k in range(d-1):
            if x[k] == x[k+1]:
                assert h[j][k] <= h[j][k+1]
        for i in range(j):
            k = c[i, j]-1
            assert 0 <= k < d and t[i][k] < t[j][k]
            if t[i][k]+1 == t[j][k]:
                assert h[i][k] <= h[j][k]
            for a in range(k, d):
                rank[j][a] = max(rank[j][a], rank[i][k]+1)
        assert tuple(rank[j]) == x
        if x[-1] == m:
            for i in range(n):
                if t[i][0] == 1 and all(a <= b+1 for a, b in zip(x, t[i][1:])):
                    assert h[j][-1] < h[i][0]
    for i in range(n-1, -1, -1):
        for j in range(i+1, n):
            k = c[i, j]
            assert best[j][k-1]+1 == k
            for a in range(k, d+1):
                best[i][a] = max(best[i][a], k)
    print("m =", m, "d =", d, "点数", n, "升维通过")


if __name__ == "__main__":
    stop = int(sys.argv[1]) if len(sys.argv) > 1 else 12
    assert stop >= 6
    check_boolean()
    data = base()
    for m in range(6, stop+1):
        verify(*data, m)
        if m < stop:
            data = extend(*data, m)
    data = base()
    for m in range(6, 9):
        more = data
        for d in range(4, 7):
            more = lift(more, m)
            verify_lift(*more, m)
        data = extend(*data, m)

