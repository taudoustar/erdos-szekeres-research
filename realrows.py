"""带整数或有理数坐标的外侧直线。使用同一目录的 extend_rows.py 和 convex_check.py。
默认运行例子。输入坐标须无三点共线，横坐标互异且都大于指定直线横坐标。"""

from fractions import Fraction
from itertools import combinations
from extend_rows import Table, Graph
from convex_check import turn, max_convex
from math import lcm
from argparse import ArgumentParser
from csv import reader, writer


def table(P):
    if not all(a[0] < b[0] for a, b in zip(P, P[1:])):
        raise ValueError("横坐标必须严格递增")
    T = [turn(a, b, c) for a, b, c in combinations(P, 3)]
    if not all(T):
        raise ValueError("有三点共线")
    return Table(len(P), "".join("+" if s > 0 else "-" for s in T))


class Strip(Graph):
    def __init__(self, Q, c, K, p=None, q=None):
        self.Q = Q = sorted(Q)
        if not Q or c >= Q[0][0]:
            raise ValueError("直线必须在所有旧点左侧")
        self.c = Fraction(c)
        super().__init__(table(Q), K, p, q)
        heights = {}
        for i, j in self.B.pair:
            x, y = Q[i]
            a, b = Q[j]
            heights[i, j] = y + (b - y) * (self.c - x) / (a - x)
        self.heights = heights
        L = sorted(heights, key=heights.get)
        for a, b in zip(L, L[1:]):
            self.arcs[b][a] = 0
            if heights[a] == heights[b]:
                self.arcs[a][b] = 0
        self.H = sorted(set(heights.values()))

    def sample(self, cell, r=1):
        h = self.H or [Fraction(0)]
        if not self.H:
            a, b = Fraction(-1), Fraction(1)
        elif cell == 0:
            a, b = h[0] - 1, h[0]
        elif cell == len(h):
            a, b = h[-1], h[-1] + 1
        else:
            a, b = h[cell - 1], h[cell]
        return [a + (b - a) * i / (r + 1) for i in range(1, r + 1)]

    def realize(self, mode="cup"):
        r, R = self.shortest(mode)
        if not r:
            return 0, self.Q
        Q = self.Q
        c = self.c
        cells = [
            len({v for (x, y), v in self.heights.items() if R.z[i, x + r, y + r] > 0})
            for i in range(r)
        ]
        assert cells == sorted(cells)
        Y = [t for i in sorted(set(cells)) for t in self.sample(i, cells.count(i))]
        W = [t - Y[0] + 1 for t in Y]
        z = W[-1] + 1
        f = [v * (2 * z - v) if mode == "cup" else v * v for v in W]
        scale = Fraction(Q[0][0] - c, 2 * max(f))
        while True:
            X = [(c + scale * w, t) for w, t in zip(f, Y)] + Q
            if all(turn(X[i], X[j], X[k]) * v > 0 for (i, j, k), v in R.z.items()):
                break
            scale /= 2
        assert table(X).ok(self.K, self.p, self.q)
        return r, X

    def intervals(self):
        # 用老点上的最长链表计算有效单元以及紧区间。
        L, _ = self.B.profile()
        I = range(len(self.H) + 1)
        U = []
        D = []
        good = []
        for i in I:
            y = self.sample(i)[0]
            u = [1] * self.B.n
            d = u.copy()
            for e, g in self.heights.items():
                c = 1 if y > g else -1
                v = u if c == 1 else d
                for j, l in L[c][e].items():
                    v[j] = max(v[j], l)
            if (
                max(u) <= self.p
                and max(d) <= self.q
                and max(a + b for a, b in zip(u, d)) <= self.K
            ):
                good.append(i)
            U.append(u)
            D.append(d)
        return good, U, D

    def cover(self):
        # 返回最多能放的杯点数，可用的单元号，以及从左至右的整数区间覆盖。
        # 在没有额外杯帽限制时使用。
        assert self.p == self.q == self.K - 1
        G, U, D = self.intervals()
        i = 0
        K = self.K
        chosen = []
        spans = []
        while i < len(G):
            a = G[i]
            best = -1
            for j in self.B.V:
                if U[a][j] + D[a][j] != K:
                    continue
                r = i
                while r + 1 < len(G) and U[a][j] + D[G[r + 1]][j] >= K:
                    r += 1
                if r > best:
                    best = r
                    end = j
            if best < 0:
                return K, [a] * K, None
            chosen.append(a)
            spans.append((a, G[best], end))
            i = best + 1
        return min(K, len(chosen)), chosen[:K], spans

    def check(self):
        a, P = self.realize("cup")
        b, Q = self.realize("cap")
        if self.p == self.q == self.K - 1:
            assert a == self.cover()[0]
        for X in (P, Q):
            assert len(max_convex(integers(X))) <= self.K
        return a, b


def integers(P):
    d = lcm(*(Fraction(z).denominator for v in P for z in v))
    return [(int(d * x), int(d * y)) for x, y in P]


def run():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--K", type=int, default=4, help="禁止凸 K+1 边形")
    parser.add_argument("--c", type=Fraction, default=Fraction(-1))
    parser.add_argument("--load")
    parser.add_argument("--save")
    parser.add_argument("--mode", choices=["cup", "cap"], default="cup")
    a = parser.parse_args()
    P = list(enumerate([0, -9, -5, -4, -9, 0]))
    if a.load:
        with open(a.load, encoding="utf-8-sig") as f:
            P = [(Fraction(x), Fraction(y)) for x, y in reader(f) if x.strip() != "x"]
    H = Strip(P, a.c, a.K)
    u, v = H.check()
    print("有效高度单元（从下至上，0 起）", H.intervals()[0])
    print("杯前段最多点数", u, "帽前段最多点数", v)
    print("覆盖区间（首单元、尾单元、右端点号）", H.cover()[2])
    m, X = H.realize(a.mode)
    print("本次添加点数", m)
    if a.save:
        with open(a.save, "w", newline="", encoding="utf-8") as f:
            w = writer(f)
            w.writerow(["x", "y"])
            w.writerows(integers(X))


if __name__ == "__main__":
    run()
