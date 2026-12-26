"""有序三元符号的左端扩充。用最短路判定添加一段帽、杯或指定前段。
仅用 Python 3.9+ 标准库。约定表内点从 0 编号。角标长度按边计。
"""

from itertools import combinations, count
from heapq import heappop, heappush
from collections import defaultdict

S = "s"
T = "t"


class Table:
    def __init__(self, n, word):
        self.n = n
        self.V = range(n)
        self.pair = list(combinations(self.V, 2))
        self.triple = list(combinations(self.V, 3))
        if n < 1 or len(word) != len(self.triple) or set(word) - set("+-"):
            raise ValueError("需要正点数及按递增三元组字典序排列的正负号")
        self.word = word
        self.z = {e: 1 if w == "+" else -1 for e, w in zip(self.triple, word)}

    def minus(self):
        return Table(self.n, self.word.translate(str.maketrans("+-", "-+")))

    def valid(self):
        for four in combinations(self.V, 4):
            a, b, c, d = [self.z[u] for u in combinations(four, 3)]
            if (a != b) + (b != c) + (c != d) > 1:
                return False
        return True

    def profile(self):
        if hasattr(self, "memo"):
            return self.memo
        # L[c][e][j] 是以 e 开始、在 j 结束的 c 链的点数最大值。
        # 同时算出以 i,j 为两端的最长链边数 M[c][i,j]。
        L = {}
        M = {}
        for c in [1, -1]:
            L[c] = P = {}
            M[c] = F = {e: 1 for e in self.pair}
            for a, b in reversed(self.pair):
                v = P[a, b] = {b: 2}
                for h in range(b + 1, self.n):
                    if self.z[a, b, h] != c:
                        continue
                    for j, s in P[b, h].items():
                        v[j] = max(s + 1, v.get(j, 0))
                for j, s in v.items():
                    F[a, j] = max(F[a, j], s - 1)
        self.memo = L, M
        return L, M

    def bounds(self):
        _, M = self.profile()
        return (
            max((M[1][r] + M[-1][r] for r in self.pair), default=1),
            max(M[1].values(), default=0),
            max(M[-1].values(), default=0),
        )

    def ok(self, K, p, q):
        if not self.valid():
            return False
        h, a, b = self.bounds()
        return h <= K and a <= p and b <= q

    def cap_sizes(self):
        # h[l][r] 是 A[l:r]（左闭右开）中最长帽的点数
        h = [[0] * (self.n + 1) for _ in range(self.n + 1)]
        _, M = self.profile()
        for r in range(1, self.n + 1):
            h[r - 1][r] = 1
            for l in reversed(range(r - 1)):
                h[l][r] = max(h[l + 1][r], h[l][r - 1], M[-1][l, r - 1] + 1)
        return h


def monochrome(t, c):
    from math import comb

    return Table(t, ("+" if c == 1 else "-") * comb(t, 3))


class Graph:
    def __init__(self, B, K, p=None, q=None):
        p = K - 1 if p is None else p
        q = K - 1 if q is None else q
        if not (K >= 2 and 1 <= p < K and 1 <= q < K) or not B.ok(K, p, q):
            raise ValueError("后段不合格，或上限超出范围")
        self.B = B
        self.K = K
        self.p = p
        self.q = q
        self.arcs = G = defaultdict(dict)

        def arc(a, b, cost):
            w = max(0, cost)
            if b not in G[a] or G[a][b] > w:
                G[a][b] = w

        # 有序符号所需的蕴含。真代表正号。
        for a, b, c in B.triple:
            v = [(a, b), (a, c), (b, c)]
            if B.z[a, b, c] < 0:
                v.reverse()
            arc(v[0], v[1], 0)
            arc(v[1], v[2], 0)
        L, _ = B.profile()
        U = [{1} for _ in B.V]
        D = [{1} for _ in B.V]
        for e in B.pair:
            if max(L[1][e].values()) > p:
                arc(e, T, 0)
            if q < K - 1:
                arc(S, e, q + 1 - max(L[-1][e].values()))
            for j, r in L[1][e].items():
                U[j].add(r)
                arc(e, ("u", j, r), 0)
            for j, r in L[-1][e].items():
                D[j].add(r)
                arc(("d", j, r), e, 0)
        # 只有一个旧点时也需要两条单边链的默认值。
        if q < K - 1:
            arc(S, T, q)
        for j in B.V:
            arc(S, ("u", j, 1), 0)
            arc(("d", j, 1), T, 0)
            for u in sorted(U[j]):
                for d in sorted(D[j]):
                    arc(("u", j, u), ("d", j, d), K + 1 - u - d)

    def labels(self, advance):
        dist = {S: 0}
        prev = {}
        seq = count()
        queue = [(0, next(seq), S)]
        while queue:
            x, _, a = heappop(queue)
            if dist[a] != x:
                continue
            for b, w in self.arcs.get(a, {}).items():
                y = advance(x, w)
                if b not in dist or y < dist[b]:
                    dist[b] = y
                    prev[b] = a
                    heappush(queue, (y, next(seq), b))
        return dist, prev

    def shortest(self, mode="cap"):
        if mode == "cap":
            f = lambda x, w: min(self.q, x + w)
        elif mode == "cup":
            f = lambda x, w: min(self.p + 1, x + w) if w <= 1 else self.p + 1
        else:
            raise ValueError("mode must be cup or cap")
        d, prev = self.labels(f)
        m = d[T]
        if m == 0:
            return 0, None
        P = self.join(monochrome(m, -1 if mode == "cap" else 1), d)
        return m, P

    def fixed(self, A):
        if not A.ok(self.K, self.p, self.q):
            return None
        h = A.cap_sizes()

        def advance(x, w):
            l = x
            r = A.n + 1
            while l + 1 < r:
                mid = (l + r) // 2
                if h[x][mid] <= w:
                    l = mid
                else:
                    r = mid
            return l

        d, prev = self.labels(advance)
        if d[T] < A.n:
            return None
        return self.join(A, d)

    def join(self, A, d):
        B = self.B
        m = A.n

        def color(i, j, k):
            if k < m:
                return A.z[i, j, k]
            if j < m:
                return -1
            if i < m:
                return 1 if i >= d.get((j - m, k - m), m) else -1
            return B.z[i - m, j - m, k - m]

        word = "".join(
            "+" if color(*v) > 0 else "-" for v in combinations(range(m + B.n), 3)
        )
        P = Table(m + B.n, word)
        assert P.ok(self.K, self.p, self.q)
        return P

    def path(self):
        dist, prev = self.labels(lambda x, w: x + w)
        u = T
        L = []
        while u != S:
            v = prev[u]
            L.append((v, self.arcs[v][u], u))
            u = v
        return dist[T], L[::-1]

    def common(self):
        # 当只能接一个点且 p=q=K-1 时给出固定两条链。
        if self.p != self.K - 1 or self.q != self.K - 1:
            raise ValueError("不适用")
        w, path = self.path()
        if w != 1:
            return None
        for d, (a, h, b) in enumerate(path):
            if h != 1:
                continue
            assert a[0] == "u" and b[0] == "d" and a[1] == b[1]
            e, f = path[d - 1][0], path[d + 1][-1]
            j = a[1]
            L = self.B.profile()[0]

            def witness(e, c):
                if e in (S, T):
                    return (j,)
                x, y = e
                if y == j:
                    return e
                l = L[c][e][j]
                t = next(
                    t
                    for t in range(y + 1, j + 1)
                    if self.B.z[x, y, t] == c and L[c][y, t].get(j) == l - 1
                )
                return (x,) + witness((y, t), c)

            return witness(e, 1), witness(f, -1)
        raise AssertionError("缺少正代价弧")
