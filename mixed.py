"""固定前后两段及“两前一后”的符号，求其余所有符号中的逐项最小、逐项最大补法。"""

from extend_rows import Table, S, T
from collections import defaultdict
from itertools import combinations


def build(A, B, X, K, p=None, q=None):
    p = K - 1 if p is None else p
    q = K - 1 if q is None else q
    m = A.n
    n = B.n
    if not (K >= 2 and 1 <= p < K and 1 <= q < K):
        raise ValueError("上限越界")
    if not A.ok(K, p, q) or not B.ok(K, p, q):
        return None
    for a, b, c in A.triple:
        for x in B.V:
            h, r, s, t = A.z[a, b, c], X[a, b, x], X[a, c, x], X[b, c, x]
            if (h != r) + (r != s) + (s != t) > 1:
                return None
    # s 必真，t 必假。其余边只表示“左真推出右真”。
    G = defaultdict(set)
    GT = defaultdict(set)

    def arc(a, b):
        if a != b:
            G[a].add(b)
            GT[b].add(a)

    for a in A.V:
        for i, j, k in B.triple:
            Y = [(a, i, j), (a, i, k), (a, j, k)]
            if B.z[i, j, k] < 0:
                Y.reverse()
            arc(Y[0], Y[1])
            arc(Y[1], Y[2])
    for a, b in A.pair:
        for i, j in B.pair:
            u = (a, i, j)
            v = (b, i, j)
            h = X[a, b, i]
            r = X[a, b, j]
            if h != r:
                for z in [u, v]:
                    if r > 0:
                        arc(S, z)
                    else:
                        arc(z, T)
            elif h < 0:
                arc(u, v)
            else:
                arc(v, u)
    # Q[c][a,i,x] 从 a 至 x 的 c 链，进入后段的边是 i x。按边数计。
    Q = {}
    for c in [1, -1]:
        Q[c] = H = {}
        for a in A.V:
            P = {}
            for i in range(a, m):
                for j in range(i + 1, m + n):
                    if i == a:
                        t = 1
                    else:
                        g = max(
                            (
                                P[r, i]
                                for r in range(a, i)
                                if (A.z[r, i, j] if j < m else X[r, i, j - m]) == c
                            ),
                            default=0,
                        )
                        t = g + 1 if g else 0
                    if j < m:
                        P[i, j] = t
                    elif t:
                        H[a, i, j - m] = t
    L = B.profile()[0]
    # 记 (a,j,r,'U') 为在给定首尾可以使用至少 r 条边的杯。
    for a in A.V:
        for j in B.V:

            def level(r):
                if r <= 1:
                    return S
                if r > p:
                    return T
                return (a, j, r, "U")

            for r in range(2, p + 1):
                arc(level(r), level(r - 1))

            def use(c, t, z):
                if c > 0:
                    arc(z, level(t))
                elif t > q:
                    arc(S, z)
                else:
                    arc(level(K + 1 - t), z)

            for c in [1, -1]:
                H = Q[c]
                use(c, max(H.get((a, i, j), 0) for i in range(a, m)), S if c > 0 else T)
                for x, y in B.pair:
                    r = L[c][x, y].get(j, 0)
                    if not r:
                        continue
                    for i in range(a, m):
                        if (a, i, x) in H:
                            use(c, H[a, i, x] + r - 1, (i, x, y))

    def reachable(g, s):
        seen = {s}
        queue = [s]
        for a in queue:
            for b in g[a]:
                if b not in seen:
                    queue.append(b)
                    seen.add(b)
        return seen

    R = reachable(G, S)
    if T in R:
        return None
    F = reachable(GT, T)

    def assemble(pos):
        def sign(i, j, k):
            if k < m:
                return A.z[i, j, k]
            if j < m:
                return X[i, j, k - m]
            if i < m:
                return 1 if pos((i, j - m, k - m)) else -1
            return B.z[i - m, j - m, k - m]

        w = "".join("+" if sign(*v) > 0 else "-" for v in combinations(range(m + n), 3))
        P = Table(m + n, w)
        assert P.ok(K, p, q)
        return P

    return assemble(lambda v: v in R), assemble(lambda v: v not in F)


def unpack(P, m):
    assert 0 < m < P.n
    A = Table(m, "".join("+" if P.z[t] > 0 else "-" for t in P.triple if t[2] < m))
    B = Table(
        P.n - m, "".join("+" if P.z[t] > 0 else "-" for t in P.triple if t[0] >= m)
    )
    X = {(i, j, k - m): P.z[i, j, k] for i, j, k in P.triple if j < m <= k}
    return A, B, X
