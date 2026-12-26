"""在固定间隙里插入一组点，检查有序三元符号能否补齐。
有序后段、线性切口和完整序列均从 0 编号。d=1 表示右侧，d=−1 表示左侧。"""

from extend_rows import Table, Graph, S, T
from collections import defaultdict
from itertools import combinations


def reverse(P):
    """倒读序列，三元组重排变号。"""
    return Table(
        P.n,
        "".join(
            "+" if P.z[P.n - 1 - c, P.n - 1 - b, P.n - 1 - a] < 0 else "-"
            for a, b, c in P.triple
        ),
    )


class Gap:
    def __init__(self, Q, t, X, K, p=None, q=None):
        p = K - 1 if p is None else p
        q = K - 1 if q is None else q
        assert 0 < t < Q.n and 1 <= p < K and 1 <= q < K
        self.P = Q
        self.t = t
        self.X = X
        self.K = K
        self.p = p
        self.q = q
        if not Q.ok(K, p, q):
            raise ValueError("旧点集超过限制")
        self.L = L = range(t)
        self.R = R = range(t, Q.n)
        # l 的局部号 i 对应原号 t−1−i，r 的局部号 j 对应原号 t+j。
        self.side = B = {
            1: Table(
                Q.n - t,
                "".join("+" if Q.z[g] > 0 else "-" for g in Q.triple if g[0] >= t),
            ),
            -1: reverse(
                Table(
                    t, "".join("+" if Q.z[g] > 0 else "-" for g in Q.triple if g[2] < t)
                )
            ),
        }
        self.arcs = {
            d: Graph(B[d], K, p if d == 1 else q, q if d == 1 else p).arcs
            for d in [1, -1]
        }
        self.land = land = set()

        def v(d, e):
            return e if e in (S, T) else (d, e)

        def fix(g, h):
            if h == 1:
                land.add((S, g))
            else:
                land.add((g, T))

        def mono(a, b, c, d):
            return (a != b) + (b != c) + (c != d) <= 1

        # 同时有左点、右点、一个新点的四元组只剩一个符号可选。
        for i, j, k in Q.triple:
            if j < t <= k:
                e = v(-1, (t - 1 - j, t - 1 - i))
                for s in (1, -1):
                    if not mono(-s, Q.z[i, j, k], X[i, k], X[j, k]):
                        fix(e, -s)
            if i < t <= j:
                e = v(1, (j - t, k - t))
                for s in (1, -1):
                    if not mono(X[i, j], X[i, k], Q.z[i, j, k], s):
                        fix(e, -s)
        # 在各侧列出从切口向外的所有单色链。
        data = defaultdict(list)
        for d in (1, -1):
            loc = B[d]
            J = loc.profile()[0]
            for c in (1, -1):
                for i in loc.V:
                    data[d, c, i].append((i, 1, S if c > 0 else T))
                for i, j in loc.pair:
                    for h, w in J[c][i, j].items():
                        data[d, c, i].append((h, w, v(d, (i, j))))
        M = Q.profile()[1]
        for i in L:
            for j in R:
                s = X[i, j]
                for u, w, g in data[-1, -s, t - 1 - i]:
                    for a, h, f in data[1, s, j - t]:
                        A, D = t - 1 - u, t + a
                        if w + h > (p if s == 1 else q) or w + h + M[-s][A, D] > K:
                            land.add((f, g) if s == 1 else (g, f))

    def build(self, A, why=False):
        if not A.ok(self.K, self.p, self.q):
            return None
        m = A.n
        G = defaultdict(set)
        GT = defaultdict(set)

        def arc(a, b):
            if a != b:
                G[a].add(b)
                GT[b].add(a)

        def var(i, v):
            if v in (S, T):
                return v
            return (i, v[0], v[1])

        for i in A.V:
            for x, y in self.land:
                arc(var(i, x), var(i, y))
        for d in (1, -1):
            H = A.cap_sizes() if d == 1 else reverse(A).cap_sizes()

            def key(i, e):
                return e if e in (S, T) else (i if d == 1 else m - 1 - i, d, e)

            G0 = self.arcs[d]
            U = set(G0).union(*(set(a) for a in G0.values()))
            for i in range(m - 1):
                for e in U:
                    arc(key(i, e), key(i + 1, e))
            for e, D in G0.items():
                for f, w in D.items():
                    for i in range(m):
                        for j in range(i, m):
                            if H[i][j + 1] > w:
                                arc(key(i, e), key(j, f))
                                break

        def reach(F, s):
            pred = {s: None}
            todo = [s]
            for a in todo:
                for b in F[a]:
                    if b not in pred:
                        pred[b] = a
                        todo.append(b)
            return pred

        lo = reach(G, S)
        if T in lo:
            if why:
                path = [T]
                while path[-1] != S:
                    path.append(lo[path[-1]])
                return path[::-1]
            return None
        if why:
            return []
        hi = reach(GT, T)
        t = self.t

        def assemble(true):
            def sign(i, j, k):
                if (
                    k < t
                    or i >= t + m
                    or (i < t and j >= t + m)
                    or (j < t and k >= t + m)
                ):
                    return self.P.z[tuple(h if h < t else h - m for h in (i, j, k))]
                if j < t:
                    return -1 if true((k - t, -1, (t - 1 - j, t - 1 - i))) else 1
                if j >= t + m:
                    return 1 if true((i - t, 1, (j - t - m, k - t - m))) else -1
                if i < t and k >= t + m:
                    return self.X[i, k - m]
                if i < t:
                    return 1
                if k >= t + m:
                    return -1
                return A.z[i - t, j - t, k - t]

            n = self.P.n + A.n
            w = "".join("+" if sign(*u) > 0 else "-" for u in combinations(range(n), 3))
            B = Table(n, w)
            assert B.ok(self.K, self.p, self.q)
            return B

        return assemble(lambda x: x in lo), assemble(lambda x: x not in hi)


def extract(P, t, k=1):
    """把 P 中从 t 开始的 k 个点当成待替换的组。"""
    if not 0 < t < t + k < P.n:
        raise ValueError("切口两侧须非空")
    word = "".join(
        "+" if P.z[v] > 0 else "-"
        for v in P.triple
        if all(i < t or i >= t + k for i in v)
    )
    Q = Table(P.n - k, word)
    X = {(i, j - k): P.z[i, t, j] for i in range(t) for j in range(t + k, P.n)}
    return Q, X
