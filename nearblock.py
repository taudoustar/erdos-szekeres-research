"""核对《首尾逐项近似》可达性、匹配、压缩与误差，只需 Python 3.9+ 标准库。"""

from collections import Counter, deque
from itertools import combinations_with_replacement, combinations, product
from math import comb
from random import Random
from argparse import ArgumentParser


def skip(t, i):
    return t[:i] + t[i + 1 :]


def tagps(t):
    return product(*[(s - 1, s) for s in t])


def allowed(u, p, q, W, g, r):
    # 在同一状态上将各种原地变换合并。特殊位先交换，必要时向上。
    # 相同 t 的各位特殊性相同。
    for s in W.intersection(u):
        if sum(x - y for x, y, t in zip(p, q, u) if t == s) > 0:
            return False
    return r in W or sum(g[x] - g[y] for x, y, t in zip(p, q, u) if t not in W) >= 0


def generate(T, edges, d, W, g):
    n = len(T)
    states = {}
    src = set()
    sink = set()
    rank = {}
    for a, t in enumerate(T):
        for i, r in enumerate(t):
            u = skip(t, i)
            ps = list(tagps(u))
            for p in ps:
                x = a, i, p
                states[x] = [
                    (a, i, q) for q in ps if p != q and allowed(u, p, q, W, g, r)
                ]
                if i + 1 < d and t[i + 1] == r:
                    states[x].append((a, i + 1, p))
                rank[x] = r
                if not i and r == 1:
                    src.add(x)
                if i == d - 1 and r + 1 == len(g):
                    sink.add(x)
    for a, b, i in edges:
        if T[b][i] != T[a][i] + 1:
            continue
        for p in tagps(skip(T[a], i)):
            if (b, i, p) in states:
                states[a, i, p].append((b, i, p))
    return states, src, sink, rank


def reach(states, src, avoid=()):
    # 对每个状态以位集保存全部可能来源。
    f = {x: 0 for x in states}
    q = deque()
    for x in src:
        if x[0] not in avoid:
            f[x] = 1 << x[0]
            q.append(x)
    while q:
        x = q.popleft()
        w = f[x]
        for y in states[x]:
            if y[0] in avoid or not w & ~f[y]:
                continue
            f[y] |= w
            q.append(y)
    return f


def matching(adj):
    pair = {}

    def search(a, seen):
        for b in adj[a]:
            if b in seen:
                continue
            seen.add(b)
            if b not in pair or search(pair[b], seen):
                pair[b] = a
                return True
        return False

    for a in adj:
        search(a, set())
    # 由交替路给出最小点覆盖。
    left = set(adj) - set(pair.values())
    todo = list(left)
    right = set()
    for a in todo:
        for b in adj[a]:
            if b in right:
                continue
            right.add(b)
            c = pair[b]
            if c not in left:
                left.add(c)
                todo.append(c)
    cut = set(adj) - left
    assert len(cut) + len(right) == len(pair)
    assert all(a in cut or b in right for a in adj for b in adj[a])
    return len(pair), cut | right


def compress(T, m, d, W, g, f, avoid, counts):
    im = set()
    for a, t in enumerate(T):
        if a in avoid:
            continue

        def bit(i, x):
            return int(bool(f[a, i, skip(tuple(x), i)]))

        x = [v - 1 for v in t]
        while True:
            y = [t[i] - 1 + bit(i, x) if t[i] in W else x[i] for i in range(d)]
            if y == x:
                break
            assert all(b >= c for b, c in zip(y, x))
            x = y
        J = [i for i, v in enumerate(t) if v not in W]
        h = {}
        w = {i: g[t[i]] - g[t[i] - 1] for i in J}
        options = []
        for z in product((0, 1), repeat=len(J)):
            y = x[:]
            for j, b in zip(J, z):
                y[j] += b
            options.append(y)
        for i in J:
            # 2*阈值，保持整数运算。
            costs = {s: set() for s in [0, 1]}
            for y in options:
                costs[bit(i, y)].add(sum(w[j] for j in J if i != j and y[j] == t[j]))
            h[i] = 2 * max(costs[1], default=-1) + 1
            assert not costs[0] or 2 * min(costs[0]) > h[i]

        def potential(y):
            ones = [j for j in J if y[j] == t[j]]
            return sum(w[i] * h[i] for i in ones) - 2 * sum(
                w[i] * w[j] for i, j in combinations(ones, 2)
            )

        x = max(options, key=potential)
        assert all(x[i] == t[i] - 1 + bit(i, x) for i in range(d))
        x = tuple(sorted(x))
        assert all(x[i] == t[i] - 1 + bit(i, x) for i in range(d))
        assert 1 <= min(x) <= max(x) < m and x not in im
        im.add(x)
    counts["injected"] += len(im)


def test(T, edges, m, d, W, g, counts, L=0):
    states, start, end, rank = generate(T, edges, d, W, g)
    f = reach(states, start)
    rev = {x: [] for x in states}
    for x in states:
        for y in states[x]:
            rev[y].append(x)
    b = reach(rev, end)
    layers = [set() for _ in range(m)]
    for x in f:
        if f[x] and b[x]:
            layers[rank[x] - 1].add(x[0])
    e = max(len(T) - comb(m + d - 2, d), 0)
    assert all(len(s) >= e for s in layers)
    adj = {}
    for v in end:
        y = v[0]
        for a in range(len(T)):
            if not (f[v] >> a) & 1:
                continue
            adj.setdefault(a, set()).add(y)
    k = d - 1
    for a in adj:
        A = T[a][1:]
        for y in adj[a]:
            B = T[y][:-1]
            counts["endpoint_pairs"] += 1
            if L:
                assert all(
                    -L <= v - u <= 1 + (k + 1) * (m // L) + (k - 1) * (L - 1)
                    for u, v in zip(A, B)
                )
            if not W:
                assert sum(g[t - 1] for t in B) <= sum(g[t] for t in A)
    size, cover = matching(adj)
    assert size >= e
    residual = reach(states, start, cover)
    assert all(not residual[v] for v in end)
    compress(T, m, d, W, g, residual, cover, counts)
    counts["cases"] += 1
    counts["positive_excess"] += int(e > 0)
    counts["matched"] += size


def main():
    if not __debug__:
        raise RuntimeError("请开启断言")
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--trials", type=int, default=600)
    par = parser.parse_args()
    rng = Random(20261226)
    counts = Counter()
    # 枚举 m=d=2 或 m=3,d=2 的全部局部边选择，每对任取方向。
    for m in (2, 3):
        d = 2
        A = list(combinations_with_replacement(range(1, m + 1), d))
        for bits in range(1 << len(A)):
            T = [t for i, t in enumerate(A) if bits >> i & 1]
            pairs = []
            for a, b in combinations(range(len(T)), 2):
                if any(abs(x - y) > 1 for x, y in zip(T[a], T[b])):
                    continue
                pairs.append(
                    [
                        (u, v, i)
                        for u, v in ((a, b), (b, a))
                        for i in range(d)
                        if T[u][i] < T[v][i]
                    ]
                )
            for edges in product(*pairs):
                for mask in range(1 << m):
                    W = {i + 1 for i in range(m) if mask >> i & 1}
                    test(
                        T,
                        edges,
                        m,
                        d,
                        W,
                        list(range(m + 1)),
                        counts,
                        2 if W == {2} else 0,
                    )
    print("two colors", dict(counts))
    for _ in range(par.trials):
        d = rng.randint(2, 6)
        m = rng.randint(2, [0, 0, 16, 9, 6, 5, 4][d])
        T = list(combinations_with_replacement(range(1, m + 1), d))
        rng.shuffle(T)
        extra = comb(m + d - 2, d - 1)
        T = T[rng.randrange(1 + min(len(T), extra + extra // 2)) :]
        T.sort(key=lambda t: sum(t) + rng.random())
        edges = []
        for a, b in combinations(range(len(T)), 2):
            if any(abs(x - y) > 1 for x, y in zip(T[a], T[b])):
                continue
            opts = [i for i in range(d) if T[a][i] < T[b][i]]
            edges.append((a, b, rng.choice(opts)))
        L = rng.randint(2, m + 1)
        W = set(range(L, m + 1, L))
        test(T, edges, m, d, W, list(range(m + 1)), counts, L)
        g = sorted(rng.sample(range(1000), m + 1))
        W = (
            {i for i in range(1, m + 1) if rng.randrange(2)}
            if rng.randrange(2)
            else set()
        )
        test(T, edges, m, d, W, g, counts)
    print("total", dict(counts))


if __name__ == "__main__":
    main()
