"""《Baek猜想5》的构造与复核。只用 Python 3.9+ 标准库，请勿加 -O。

python laced_cups.py
python laced_cups.py --exhaustive 6
python laced_cups.py --grid 150 --max-m 10
输入有序对的红蓝标号时，红是 1，蓝是 2。序列下标从 0 开始。
"""
import argparse
from itertools import combinations
from math import comb
from random import Random


def ranks(n, edges):
    A, B, C, D = ([1] * n for _ in range(4))
    for v in range(n):
        for u in range(v):
            col = edges[u, v]
            assert col in (1, 2)
            if col == 1:
                A[v] = max(A[v], A[u] + 1)
            else:
                B[v] = max(B[v], B[u] + 1)
        B[v] = max(B[v], A[v])
    for u in range(n-1, -1, -1):
        for v in range(u+1, n):
            if edges[u, v] == 1:
                C[u] = max(C[u], C[v] + 1)
            else:
                D[u] = max(D[u], D[v] + 1)
        C[u] = max(C[u], D[u])
    return A, B, C, D


def grid(n, edges):
    A, B, C, D = ranks(n, edges)
    m = max(B)
    assert m == max(C) and m >= 2
    cut = max(v for v in range(n) if C[v] == m)
    pos = [(A[v], B[v]) if v <= cut else (m+1-C[v], m+1-D[v])
           for v in range(n)]
    for v, (i, j) in enumerate(pos):
        assert 1 <= i <= j <= m
        assert i != 1 or B[v] == j
        assert j != m or C[v] == m+1-i
    for (u, v), c in edges.items():
        assert pos[u][c-1] < pos[v][c-1]
    return m, pos


class Network:
    """每个状态的编号是 s，入口节点为 2s，出口节点为 2s+1。"""
    def __init__(self, pos, edges, m):
        self.pos = pos
        self.m = m
        self.size = 4 * len(pos)
        self.arcs = []
        self.used = []
        def arc(x, y, cost=0, finite=False):
            self.arcs.append((x, y, cost, finite))
            self.used.append(0)
        for s in range(2*len(pos)):
            arc(2*s, 2*s+1, finite=True)
        for v, (i, j) in enumerate(pos):
            if i == j:
                arc(4*v+1, 4*v+2)
            if j == m:
                for w, (x, y) in enumerate(pos):
                    if x == 1 and i <= y+1:
                        arc(4*v+3, 4*w, 1)
        for (u, v), col in edges.items():
            i, j = pos[u]
            x, y = pos[v]
            if col == 1 and x == i+1 and abs(j-y) <= 1:
                arc(4*u+1, 4*v)
            if col == 2 and y == j+1 and abs(i-x) <= 1:
                arc(4*u+3, 4*v+2)

    def optimize(self):
        # 收益为正的剩余环，每次增广一个单位。没有这种环时输出高度。
        size = self.size
        gain = 0
        while True:
            h = [0]*size
            parent = [None]*size
            residual = []
            for a, (x, y, w, finite) in enumerate(self.arcs):
                if not finite or not self.used[a]:
                    residual.append((x, y, w, a, 1))
                if self.used[a]:
                    residual.append((y, x, -w, a, -1))
            for _ in range(size):
                end = None
                for x, y, w, a, sign in residual:
                    if h[y] < h[x]+w:
                        h[y] = h[x]+w
                        parent[y] = x, a, sign
                        end = y
                if end is None:
                    return h, gain
            for _ in range(size):
                end = parent[end][0]
            node = end
            extra = 0
            while True:
                node, a, sign = parent[node]
                self.used[a] += sign
                extra += self.arcs[a][2] * sign
                assert self.used[a] >= 0
                if node == end:
                    break
            assert extra > 0
            gain += extra
            assert gain <= self.m

    def check(self, h, f):
        conservation = [0]*self.size
        paid = set()
        drops = 0
        total = 0
        for (x, y, w, finite), z in zip(self.arcs, self.used):
            assert z in (0, 1)
            conservation[x] -= z
            conservation[y] += z
            total += w*z
            if not finite or z == 0:
                assert h[y] >= h[x]+w
            if z == 1:
                assert h[y] <= h[x]+w
            if finite and h[x] > h[y]:
                paid.add(x//4)
                drops += h[x]-h[y]
        assert not any(conservation)
        assert total == drops == f and len(paid) <= f
        kept = {v: p for v, p in enumerate(self.pos) if v not in paid}
        m = self.m
        F = [-1]*(m+2)
        for v, (i, j) in kept.items():
            if j == m:
                for t in range(i, m+2):
                    F[t] = max(F[t], h[4*v+2])
        images = set()
        for v, (i, j) in kept.items():
            r, u = h[4*v], h[4*v+2]
            assert i != 1 or r > F[j+1]
            assert j != m or u <= F[i]
            options = set()
            for x in (i-1, i):
                for y in (j-1, j):
                    if x == i-1 + (r > F[y+1]) and y == j-1 + (u > F[x+1]):
                        assert 1 <= x and y <= m-1
                        if x <= y:
                            options.add((x, y))
            assert options and not (options & images)
            images.update(options)
        assert len(kept) <= len(images) <= comb(m, 2)
        return len(paid)

    def sort_paths(self, f):
        # 直接把每层的占用按位置排序，核对排完序后每一步仍可走。
        m = self.m
        occupied = set()
        arcs = set()
        returns = []
        for (x, y, w, finite), z in zip(self.arcs, self.used):
            if finite and z:
                occupied.add(x//2)
            if not finite and not w:
                arcs.add((x//2, y//2))
            if z and w:
                returns.append((x//2, y//2))
        slots = [[] for _ in range(m)]
        def key(s):
            loc = self.pos[s//2]
            phase = s % 2
            return loc[phase], loc[1-phase]
        turns = {x//2 for (x, y, w, finite), z in zip(self.arcs, self.used)
                 if z and not w and not finite and x//4 == y//4}
        for s in occupied:
            if s % 2 == 1 and s-1 in occupied and key(s) == key(s-1):
                # 两个状态也可能分别被不同的路径占用。
                if s-1 in turns:
                    continue
            t, lane = key(s)
            to = s
            if s in turns:
                to += 1
            slots[t-1].append((lane, -(s % 2), s, to))
        for layer in slots:
            layer.sort()
            assert len(layer) == f
        paths = []
        for a in range(f):
            steps = [layer[a][2:] for layer in slots]
            assert steps[0][0] % 2 == 0 and steps[-1][1] % 2 == 1
            assert sum(x != y for x, y in steps) == 1
            for x, y in steps:
                assert x == y or (x, y) in arcs
            for (_, x), (y, _) in zip(steps, steps[1:]):
                assert (x, y) in arcs
            path = [x//2 for x, _ in steps]
            assert self.pos[path[-1]][0] <= self.pos[path[0]][1]+1
            paths.append(path)
        assert sorted(x//2 for x, _ in returns) == [z[-1] for z in paths]
        assert sorted(y//2 for _, y in returns) == [z[0] for z in paths]
        return paths
def check_witnesses(n, edges, m, paths):
    # 直接按首边、末边做动态规划，不使用三角坐标。
    def good(t):
        return all(x < y for x, y in zip(t, t[1:])) and all(
            edges[a, b] <= edges[b, c] for a, b, c in zip(t, t[1:], t[2:]))
    left = {}
    right = {}
    L = [[i] for i in range(n)]
    U = [[i] for i in range(n)]
    for i in range(n):
        for j in range(i+1, n):
            t = max(([i], *(left[h, i] for h in range(i)
                            if edges[h, i] <= edges[i, j])), key=len) + [j]
            left[i, j] = t
            L[j] = max(L[j], t, key=len)
    for j in range(n-1, -1, -1):
        for i in range(j):
            t = [i] + max(([j], *(right[j, h] for h in range(j+1, n)
                                  if edges[i, j] <= edges[j, h])), key=len)
            right[i, j] = t
            U[i] = max(U[i], t, key=len)
    assert max(map(len, L)) == max(map(len, U)) == m
    assert len(paths) >= n - comb(m, 2)
    for first, second in combinations(paths, 2):
        assert first[0] < second[0] <= first[-1] < second[-1]
    result = []
    for path in paths:
        assert good(path) and len(path) == m
        p, q = path[0], path[-1]
        r = min(len(L[p]), m-1)
        a, b = L[p][-r:], U[q][:m-r]
        assert len(a)+len(b) == m and a[-1] == p and b[0] == q
        assert good(a) and good(b)
        result.append((path, a, b))
    return result


def construct(n, edges):
    m, pos = grid(n, edges)
    net = Network(pos, edges, m)
    h, f = net.optimize()
    net.check(h, f)
    paths = net.sort_paths(f)
    return check_witnesses(n, edges, m, paths)


def for_triples(n, caps):
    """caps 是递增下标三元组的集合。其余三元组标为杯。"""
    assert all(0 <= a < b < c < n for a, b, c in caps)
    edges = {(a, b): 1 for a, b in combinations(range(n), 2)}
    for a, b, _ in caps:
        edges[a, b] = 2
    if any(edges[b, c] == 2 for a, b, c in caps):
        raise ValueError("存在四点帽")
    result = construct(n, edges)
    for witness in result:
        for chain in witness:
            assert all(t not in caps for t in zip(chain, chain[1:], chain[2:]))
    return result


def random_grid(m, holes, rng):
    # 从三角格删去若干格，随机取一个与逐坐标比较相容的全序。
    cells = [(i, j) for i in range(m) for j in range(i, m)]
    left = set(cells) - set(rng.sample(cells, holes))
    order = []
    while left:
        candidates = []
        min_y = m
        for i, j in sorted(left):
            if j < min_y:
                candidates.append((i, j))
                min_y = j
        z = rng.choice(candidates)
        order.append(z)
        left.remove(z)
    edges = {}
    for a, b in combinations(range(len(order)), 2):
        allowed = [d+1 for d in (0, 1) if order[a][d] < order[b][d]]
        edges[a, b] = rng.choice(allowed)
    return len(order), edges


def main():
    cfg = argparse.ArgumentParser()
    cfg.add_argument("--exhaustive", type=int, default=0)
    cfg.add_argument("--grid", type=int, default=0)
    cfg.add_argument("--max-m", type=int, default=9)
    args = cfg.parse_args()
    rng = Random(258197)
    n, edges = random_grid(7, 3, rng)
    caps = {(a, b, c) for a, b, c in combinations(range(n), 3)
            if edges[a, b] > edges[b, c]}
    result = for_triples(n, caps)
    print("例子共有", n, "点。下标从 0 开始。以下每行依次列出最长杯、前配链、后配链。")
    for t, a, b in result:
        print(t, a, b)
    for n in range(2, args.exhaustive+1):
        pairs = list(combinations(range(n), 2))
        total = 1 << len(pairs)
        for x in range(total):
            edges = {pair: 1+((x >> h) & 1) for h, pair in enumerate(pairs)}
            construct(n, edges)
        print(n, "点的全部", total, "种边标号通过。")
    for _ in range(args.grid):
        m = rng.randint(2, args.max_m)
        n, edges = random_grid(m, rng.randrange(m), rng)
        result = construct(n, edges)
        assert len(result) >= n-comb(m, 2)
        assert len(result[0][0]) == m
    if args.grid:
        print(args.grid, "组随机三角格通过。")
    print("全部核对通过。")


if __name__ == "__main__":
    main()


