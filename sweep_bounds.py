"""双重排序与首尾计数。Python 3.9+，无需第三方包。

python sweep_bounds.py --test
python sweep_bounds.py 100000000 10000
"""

from argparse import ArgumentParser
from functools import lru_cache
from fractions import Fraction
from itertools import combinations, product
from math import comb, isqrt
from random import Random
from collections import defaultdict


def det(a, b, c):
    return (b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0])


def ranks(P):
    n = len(P)
    assert all(P[i][0] < P[i + 1][0] for i in range(n - 1))
    slopes = {
        (i, j): Fraction(P[j][1] - P[i][1], P[j][0] - P[i][0])
        for i, j in combinations(range(n), 2)
    }
    assert all(slopes[i, j] != slopes[j, k] for i, j, k in combinations(range(n), 3))
    U = {}
    C = {}
    for i, j in slopes:
        U[i, j] = 1 + max(
            (U[k, i] for k in range(i) if slopes[k, i] < slopes[i, j]), default=0
        )
    for i, j in reversed(list(slopes)):
        C[i, j] = 1 + max(
            (C[j, k] for k in range(j + 1, n) if slopes[i, j] > slopes[j, k]), default=0
        )
    return slopes, U, C


def exchange(P, U, M):
    """由入杯的精确边数计算一个满足介值条件的交换步号。M 为杯的最大允许边数。"""
    n = len(P)
    flip = {}
    for j in range(M + 1):
        reach = [0] * n
        for (a, b), u in U.items():
            if M - (u - 1) <= j:
                reach[a] |= 1 << b
                for p in range(a + 1, b):
                    if det(P[a], P[p], P[b]) > 0:
                        reach[p] |= 1 << b
        for p in reversed(range(n)):
            for q in range(p + 1, n):
                if reach[p] >> q & 1:
                    reach[p] |= reach[q]
            for q in range(p + 1, n):
                if reach[p] >> q & 1:
                    flip.setdefault((p, q), M + 1 - j)
    assert set(flip) == set(U)
    return flip


def sweeps(P, m=None, d=None):
    n = len(P)
    assert n >= 2
    sl, I, W = ranks(P)
    m = m or max(I.values()) + 1
    d = d or max(W.values())
    assert max(I.values()) < m and max(W.values()) <= d
    U = exchange(P, I, m - 1)
    rev = lambda i, j: (n - 1 - j, n - 1 - i)
    J = {rev(i, j): k for (i, j), k in W.items()}
    R = exchange([(-x, -y) for x, y in reversed(P)], J, d)
    C = {ij: R[rev(*ij)] for ij in I}
    T = []
    for p in range(n):
        # -∞ 以及实际能提升 g_p 的每个左邻点的斜率已经足够。
        K = [(0, 0)]
        for q in range(p):
            w = max(
                (W[p, k] for k in range(p + 1, n) if sl[p, k] <= sl[q, p]), default=0
            )
            K.append((I[q, p], w))
        T.append(tuple(1 + max(g for g, w in K if w < i) for i in range(1, d + 1)))
    assert len(set(T)) == n and all(
        1 <= v[0] <= v[-1] <= m and list(v) == sorted(v) for v in T
    )
    for (i, j), s in sl.items():
        g = max((I[k, j] for k in range(j) if sl[k, j] <= s), default=0)
        w = max((W[i, k] for k in range(i + 1, n) if sl[i, k] <= s), default=0)
        assert I[i, j] <= U[i, j] <= g and W[i, j] <= C[i, j] <= w
        r = C[i, j] - 1
        assert T[i][r] <= U[i, j] < T[j][r]
    for i, j, k in combinations(range(n), 3):
        for A in (C, U):
            assert min(A[i, j], A[j, k]) <= A[i, k] <= max(A[i, j], A[j, k])
        if sl[i, j] < sl[j, k]:
            assert U[i, j] < U[j, k]
        else:
            assert C[i, j] > C[j, k]
    return (
        T,
        C,
        U,
        sum(c != W[i, j] for (i, j), c in C.items()),
        sum(u != I[i, j] for (i, j), u in U.items()),
    )


def J(H, D, K):
    return 2 * (K + 2 * D) * (2 * H + D) + 2 * H * (2 * D + 1) * ((H + D + K - 1) // K)


def G(m, D):
    assert 1 <= D <= m

    @lru_cache(None)
    def rec(H):
        ans = H * (H + D)
        if H <= 2 * D:
            return ans
        return min(ans, rec(H // 2) + rec((H + 1) // 2) + J(H, D, isqrt(D * H - 1) + 1))

    return min(comb(m + 1, 2), m * (D + 1) + rec(m))


def test_trimming(M, lo, s, hi, D, K):
    """M 为 (A,L,a,b) 列表。核对第 4、5 节，并返回出现 (6) 的次数。"""
    H = hi - lo + 1
    p = K + 2 * D
    assert all(
        lo <= A <= s < b <= hi and -D <= a - A <= 1 and -D <= b - L <= 1
        for A, L, a, b in M
    )
    assert len({v[:2] for v in M}) == len(M) == len({v[2:] for v in M})

    def mark(L, i, j, sign):
        bins = defaultdict(list)
        for v in L:
            bins[v[i]].append(v)
        return {
            v
            for row in bins.values()
            for v in sorted(row, key=lambda u: sign * u[j])[p:]
        }

    S = mark(M, 1, 0, -1)
    T = mark(M, 2, 3, 1)
    B = mark(S, 0, 1, -1) & mark(T, 3, 2, 1)
    assert len(M) - len(B) <= 2 * p * (2 * H + D)

    # 每行每列各保留一个见证。
    def index(L, i, j, sign):
        out = {}
        for v in L:
            if v[i] not in out or sign * v[j] > sign * out[v[i]][j]:
                out[v[i]] = v
        return out

    maxA = index(M, 1, 0, 1)
    maxL = index(S, 0, 1, 1)
    mina = index(T, 3, 2, -1)
    minb = index(M, 2, 3, -1)
    low = {}
    high = {}
    count = 0
    ix = lambda v: (v[3], (v[2] - lo + D) // K)
    iy = lambda v: (v[0], (v[1] - s) // K)
    for v in B:
        low[ix(v)] = min(v, low.get(ix(v), v), key=lambda x: x[2])
        high[iy(v)] = max(v, high.get(iy(v), v), key=lambda x: x[1])
    for z in B:
        x = low[ix(z)]
        y = high[iy(z)]
        R = maxL[x[0]]
        R1 = maxA[R[1]]
        F = mina[y[3]]
        F1 = minb[F[2]]
        assert R[1] - x[1] >= p and R1[0] - x[0] >= p
        assert y[2] - F[2] >= p and y[3] - F1[3] >= p
        if z[2] - x[2] <= 2 * D or y[1] - z[1] <= 2 * D:
            continue
        assert x[3] == z[3] and y[0] == z[0]
        assert z[2] - x[2] <= K and y[1] - z[1] <= K
        assert y[0] <= R1[0] and y[1] <= R1[1] and F1[2] <= x[2] and F1[3] <= x[3]
        assert x[1] >= R1[0] - 1 and x[0] >= x[2] - 1
        assert y[1] >= y[3] - 1 and F1[3] >= y[2] - 1
        assert z[1] >= z[3] - 1 and z[0] >= z[2] - 1
        count += 1
    assert len(M) - count <= J(H, D, K)
    return count


def check():
    from forest_check import POINTS
    from convex_check import lower_example

    rng = Random(31861)
    cases = [POINTS] + [lower_example(k) for k in range(3, 9)]
    for _ in range(600):
        P = []
        for i in range(rng.randrange(3, 23)):
            while True:
                x = (i, rng.randrange(-2000, 2001))
                if all(det(a, b, x) for a, b in combinations(P, 2)):
                    break
            P.append(x)
        cases.append(P)
    changes = [0, 0]
    for P in cases:
        t, c, u, x, y = sweeps(P)
        changes[0] += x
        changes[1] += y
    print(
        len(cases),
        "sets;",
        sum(comb(len(P), 3) for P in cases),
        "triples; changes C,U",
        *changes
    )
    print("labels of 14 points", sweeps(POINTS, 4, 3)[0])
    N = Z = 0
    # 这些仅是首尾表，未要求满足禁形条件。强制出现大量三条杯的候选组合。
    for i in range(160):
        s = rng.randrange(20, 83)
        r = s + rng.randrange(20, 83)
        D = rng.randrange(1, 6)
        K = rng.randrange(2 * D + 2, 4 * D + 8)
        M = []
        used = set()
        L = list(product(range(1, s + 1), range(s + 1, r + 1)))
        rng.shuffle(L)
        for A, w in L:
            if i % 5:
                a = A + rng.randint(-D, 1)
                b = w + rng.randint(-D, 1)
            else:
                a, b = A, w
            if 1 <= a <= s + 1 <= b <= r and (a, b) not in used:
                M.append((A, w, a, b))
                used.add((a, b))
        Z += test_trimming(M, 1, s, r, D, K)
        N += len(M)
    print(160, "tables;", N, "pairs;", Z, "triples satisfying (6)")
    assert Z > 0 and min(changes) > 0


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("m", nargs="?", type=int, default=1000000)
    parser.add_argument("D", nargs="?", type=int, default=10)
    parser.add_argument("--test", action="store_true")
    a = parser.parse_args()
    if a.test:
        check()
    print("m", a.m, "D", a.D, "bound", G(a.m, a.D), "all ends", comb(a.m + 1, 2))
