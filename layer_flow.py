"""检验《相邻两层与长杯数量》的组合部分。仅需 Python 3.9+ 标准库。"""

from bisect import bisect_left, bisect_right
from itertools import combinations, combinations_with_replacement as cwr, product
from random import Random
from math import comb
from collections import Counter
from argparse import ArgumentParser


def erase(u, i):
    return u[:i] + u[i + 1 :]


def insert(p, r, first):
    z = r + 1 - first
    i = (bisect_right if first else bisect_left)(p, z)
    return p[:i] + (z,) + p[i:], i


def close(x, y):
    return all(abs(a - b) <= 1 for a, b in zip(x, y))


def lift(p, q, i, j, c):
    return [
        l
        for l, (x, y) in enumerate(zip(p, q))
        if y == x + 1 and l + (l >= i) <= c <= l + (l >= j)
    ]


def local(m, d):
    Q = list(cwr(range(1, m + 1), d - 1))
    count = block = 0
    for r in range(1, m):
        for p, q in product(Q, repeat=2):
            if not close(p, q):
                continue
            for x, y in product(range(2), repeat=2):
                v, i = insert(p, r, x)
                w, j = insert(q, r, y)
                assert close(v, w)
                for c in range(d):
                    if v[c] >= w[c]:
                        continue
                    if x and not y and i == c == j:
                        assert v[c] == r and w[c] == r + 1
                        block += 1
                    else:
                        assert lift(p, q, i, j, c)
                        count += 1
    return count, block


class Network:
    def __init__(self):
        self.res = {}

    def add(self, u, v, h):
        self.res.setdefault(u, {})[v] = h
        self.res.setdefault(v, {})[u] = 0

    def cut(self, s, t):
        flow = 0
        while True:
            parent = {s: None}
            order = [s]
            for v in order:
                for u, c in self.res.get(v, {}).items():
                    if c and u not in parent:
                        order.append(u)
                        parent[u] = v
            if t not in parent:
                return flow, set(parent)
            v = t
            while v != s:
                u = parent[v]
                self.res[u][v] -= 1
                self.res[v][u] += 1
                v = u
            flow += 1


def rank_flow(m, d, P, E, strict):
    N = Network()
    s, t = "source", "sink"
    top = len(P) * d + 1
    ext = 1 if strict else top
    for v in P:
        for i in range(d):
            N.add((v, i, 0), (v, i, 1), 1)
            if i and v[i - 1] == v[i]:
                for j in range(2):
                    N.add((v, i - 1, j), (v, i, j), top)
        if v[0] == 1:
            N.add(s, (v, 0, 0), ext)
        if v[-1] == m:
            N.add((v, d - 1, 1), t, ext)
    for (v, w), i in E.items():
        N.add((v, i, 1), (w, i, 0), top)
    return N.cut(s, t)


def good_count(m, d, P, E):
    # 与割独立的可达性程序。传播全部首点。
    D = {(v, i): set() for v in P for i in range(d)}
    G = set()
    out = {v: [] for v in P}
    for (u, v), i in E.items():
        out[u].append((v, i))
    for v in P:
        if v[0] == 1:
            D[v, 0].add(v)
        for i in range(1, d):
            if v[i] == v[i - 1]:
                D[v, i].update(D[v, i - 1])
        if v[-1] == m and any(close(w[1:], v[:-1]) for w in D[v, d - 1]):
            G.add(v)
        for w, i in out[v]:
            D[w, i].update(D[v, i])
    return G


def sheets(m, d, A, b, E, G, cnt):
    Q = [{} for s in range(m + 1)]
    dup = 0
    for v in A:
        for r in range(1, m):
            p = bisect_right(v, r) - 1
            first = p >= 0 and v[p] == r and b[v, p]
            second = p + 1 < d and v[p + 1] == r + 1 and not A[v][p + 1]
            if first and second:
                dup += 1
                # 可任选其一。交替留取两种。
                if (dup + r) % 2:
                    first = False
                else:
                    second = False
            if first or second:
                i = p if first else p + 1
                z = erase(v, i)
                assert z not in Q[r]
                Q[r][z] = v, i
    diag = 0
    for w in cwr(range(1, m + 1), d - 2):
        last = None
        for s in range(1, m + 1):
            v = tuple(sorted(w + (s, s)))
            H = A[v][bisect_right(v, s) - 1]
            L = b[v, bisect_left(v, s)]
            if last is not None:
                assert H >= last
                diag += H - last
            else:
                assert H == 1
            last = L
        assert last == 0
    assert diag >= dup
    cnt["duplicates"] += dup
    excess = nt = 0
    for r in range(1, m):
        D = Q[r]
        nt += len(D)
        for p, q in combinations(D, 2):
            if not close(p, q):
                continue
            v, i = D[p]
            w, j = D[q]
            if (v, w) in E:
                assert lift(p, q, i, j, E[v, w])
            else:
                assert lift(q, p, j, i, E[w, v])
        # 每个低维切片的超额由 G 中终点支付。
        counts = Counter()
        credit = Counter()
        for p, (v, i) in D.items():
            for K in set(combinations(p, d - 3)):
                counts[K] += 1
                if v in G and p.count(m) > K.count(m):
                    credit[K] += 1
        for K, n in counts.items():
            e = max(0, n - comb(m, 2))
            assert e <= credit[K]
            excess += e
    assert excess <= 2 * (d - 1) * (d - 2) * len(G)
    cnt["sheet_excess"] += excess
    return nt


def trial(m, d, P, rng, cnt):
    # 只生成相邻点对，较远点对有增加坐标且不参加网络与还原。
    P = sorted(P, key=lambda t: sum(t) + rng.random())
    E = {}
    for v, w in combinations(P, 2):
        if close(v, w):
            E[v, w] = rng.choice([i for i in range(d) if v[i] < w[i]])
    G = good_count(m, d, P, E)
    W = list(cwr(range(1, m + 1), d))
    h = len(W) - len(P)
    M = m + d - 2
    B = comb(M, d - 1)
    R = comb(M - 1, d - 2)
    V = set(P)
    for strict in (False, True):
        F, Z = rank_flow(m, d, P, E, strict)
        A = {}
        b = {}
        for v in W:
            av = []
            bv = []
            for i, r in enumerate(v):
                changed = (r == 1 and (v, 0, 0) not in Z) or (
                    r == m and (v, d - 1, 1) in Z
                )
                if v in V and not changed:
                    av.append(int((v, i, 0) in Z))
                    bv.append(int((v, i, 1) in Z))
                else:
                    av.append(1)
                    bv.append(0)
                b[v, i] = bv[-1]
                assert bv[i] <= av[i]
                if i and v[i - 1] == r:
                    assert av[i] >= av[i - 1] and bv[i] >= bv[i - 1]
            A[v] = av
            if v[0] == 1:
                assert av[0] == 1
            if v[-1] == m:
                assert bv[-1] == 0
        for (u, v), c in E.items():
            assert b[u, c] <= A[v][c]
        nt = sheets(m, d, A, b, E, G, cnt)
        charge = F + 2 * R * strict + d * h
        assert nt >= m * B - charge + R
        val = (B + R - charge - 4 * len(G)) * M * (M - 1) + 2 * m * (m - 1) * B
        assert val <= 0
        cnt["networks"] += 1
        cnt["flow"] += F
        cnt["all_sheets"] += nt
    cnt["instances"] += 1


def main():
    if not __debug__:
        raise RuntimeError("请开启断言")
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--trials", type=int, default=800)
    args = parser.parse_args()
    print("liftable steps and forbidden steps")
    for j in range(2, 7):
        print((6, j), local(6, j))
    rng = Random(20261227)
    c = Counter()
    W = list(cwr(range(1, 4), 3))
    for S in range(1 << len(W)):
        trial(3, 3, [v for i, v in enumerate(W) if (S >> i) & 1], rng, c)
    for _ in range(args.trials):
        d = rng.randint(3, 6)
        m = rng.randint(3, {3: 9, 4: 6, 5: 5, 6: 4}[d])
        W = list(cwr(range(1, m + 1), d))
        rng.shuffle(W)
        trial(m, d, W[rng.randint(0, comb(m + d - 2, d - 1)) :], rng, c)
    print(dict(c))


if __name__ == "__main__":
    main()
