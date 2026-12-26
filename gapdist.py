"""中间一段的最大允许长度。局部最短路与两侧之间的最小瓶颈路。
依赖 middle.py 及 extend_rows.py。各点、各行均从 0 编号。
"""

from middle import Gap, reverse, extract, S, T
from extend_rows import monochrome
from itertools import count
from heapq import heappush, heappop
from collections import defaultdict


def local(F, start, advance):
    d = {start: 0}
    seq = count()
    q = [(0, next(seq), start)]
    while q:
        k, _, x = heappop(q)
        if d[x] != k:
            continue
        for y, w in F.get(x, {}).items():
            j = advance(k, w)
            if y not in d or j < d[y]:
                d[y] = j
                heappush(q, (j, next(seq), y))
    return d


def step(H):
    m = len(H) - 1

    def f(k, w):
        lo = k
        hi = m + 1
        while hi > lo + 1:
            r = (hi + lo) // 2
            if H[k][r] <= w:
                lo = r
            else:
                hi = r
        return lo

    return f


class Dist:
    def __init__(self, B):
        self.B = B
        self.first = [(1, S), (-1, S)]
        self.exits = defaultdict(set)
        for d in (1, -1):
            self.exits[d].add((T, T))
        for a, b in B.land:
            if a == S:
                self.first.append(b)
            else:
                d, x = a
                assert b == T or b[0] == -d
                self.exits[d].add((x, b))

    def bottleneck(self, advance):
        # 队列中的点是某一侧局部路段的入口，或特殊点 S,T。
        dis = {S: 0}
        path = {S: []}
        q = [(0, 0, S)]
        seq = count(1)
        while q:
            h, _, a = heappop(q)
            if dis[a] != h:
                continue
            if a == T:
                return h, path[a]

            def relax(b, x, g):
                z = max(h, g)
                if b not in dis or z < dis[b]:
                    dis[b] = z
                    path[b] = path[a] + [(a, x, g, b)]
                    heappush(q, (z, next(seq), b))

            if a == S:
                for b in self.first:
                    relax(b, S, 0)
            else:
                d, u = a
                L = local(self.B.arcs[d], u, advance[d])
                for x, b in self.exits[d]:
                    if x in L:
                        relax(b, x, L[x])
        raise AssertionError("应有直接从一侧到达终点的路段")

    def test(self, A):
        if not A.ok(self.B.K, self.B.p, self.B.q):
            return False
        f = {1: step(A.cap_sizes()), -1: step(reverse(A).cap_sizes())}
        v, _ = self.bottleneck(f)
        return v >= A.n

    def length(self, mode="cup"):
        """只求杯、帽时用与段长无关的两种距离。返回最大点数与上界路径。"""
        if mode not in ("cup", "cap"):
            raise ValueError("mode must be cup or cap")
        d = 1 if mode == "cap" else -1
        H = self.B
        z, path = self.bottleneck(
            {d: lambda k, w: k + w, -d: lambda k, w: k + w if w <= 1 else H.K + 1}
        )
        assert z <= (H.q if mode == "cap" else H.p)
        return z, path

    def maxblock(self, mode="cup"):
        z, path = self.length(mode)
        if not z:
            return 0, None, path
        a = monochrome(z, 1 if mode == "cup" else -1)
        P = self.B.build(a)
        assert P
        return z, P[0], path


if __name__ == "__main__":
    from extend_rows import Table

    P = Table(6, "+++++++-++-----+-+++")
    for i in range(1, P.n - 1):
        Q, X = extract(P, i)
        H = Dist(Gap(Q, i, X, 4))
        print("替换点", i)
        for mode in ("cup", "cap"):
            z, Y, path = H.maxblock(mode)
            print(mode, "最多", z, "时的表", Y.word, "上界路径", path)
