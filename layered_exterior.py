"""分层外积、两种出口的最大流以及遗传秩亏的复核。Python 3.10+ 标准库。

python -B layered_exterior.py --test
python -B layered_exterior.py --load points32.csv
"""
from argparse import ArgumentParser
from collections import deque
from itertools import combinations
from math import comb
from pathlib import Path
from random import Random

from cup_exterior import PRIME, events, example_set, slots, read_file, rank
from convex_check import max_convex


def layered(n, edges, m, seed=1, unit=False):
    """第 h 次和第 h-1 次之间的跃迁使用第 h 个标量。"""
    rng = Random(seed)
    masks, steps = slots(m, m)
    levels = [s.bit_count() for s in masks]
    rows = [[1]+[0]*(len(masks)-1) for _ in range(n)]
    # 第 i 行保存以 i 为倒数第二点、用最后出边完成的各次外积。
    last = {i: j for i, j in edges}
    pen = [[0]*len(masks) for _ in range(n)]
    data = {}
    for i, j in edges:
        x = [rng.randrange(1, PRIME) for _ in range(m)]
        a = [1 if unit else rng.randrange(1, PRIME) for _ in range(m+1)]
        data[i, j] = (a, x)
        tmp = [0]*len(masks)
        for moves, w in zip(steps, x):
            for r, s, sign in moves:
                tmp[s] += sign * rows[i][r] * w
        if j == last[i]:
            pen[i] = [z % PRIME for z in tmp]
        rows[j] = [(v + a[h]*z) % PRIME for v, z, h in zip(rows[j], tmp, levels)]
    return rows, pen, data


def direct(n, edges, m, data):
    """按点子集枚举，独立计算每一条杯的贡献。"""
    out = [[1]+[0]*((1 << m)-1) for _ in range(n)]
    time = {e: t for t, e in enumerate(edges)}
    longest = 0
    for size in range(2, n+1):
        for path in combinations(range(n), size):
            pairs = list(zip(path, path[1:]))
            if any(time[x] >= time[y] for x, y in zip(pairs, pairs[1:])):
                continue
            longest = max(longest, size-1)
            if size > m+1:
                continue
            v = {0: 1}
            for k, e in enumerate(pairs, start=1):
                a, x = data[e]
                result = {}
                for s, val in v.items():
                    for i, z in enumerate(x):
                        if s >> i & 1:
                            continue
                        j = s | (1 << i)
                        parity = sum(s >> p & 1 for p in range(i+1, m))
                        result[j] = result.get(j, 0)+(-1)**parity * val * a[k] * z
                v = result
            for j, val in v.items():
                out[path[-1]][j] = (out[path[-1]][j]+val) % PRIME
    return out, longest


def subrank(rows, m, degrees):
    idx = [i for i in range(1 << m) if degrees >> i.bit_count() & 1]
    return rank([[row[i] for i in idx] for row in rows])


def max_flow(n, edges, h, early):
    """每个状态拆成连一条单位边的两点。仅在边的两个端点处建立新时刻。"""
    assert h >= 1
    graph = [[], []]

    def node():
        graph.append([])
        return len(graph)-1

    def link(a, b, cap=n+1):
        graph[a].append([b, cap, len(graph[b])])
        graph[b].append([a, 0, len(graph[a])-1])

    def state():
        a, b = node(), node()
        link(a, b, 1)
        return a, b

    layers = h+1-int(early)
    current = []
    for _ in range(n):
        row = [state() for _ in range(layers)]
        current.append([b for a, b in row])
        link(0, row[0][0])
    last = {i: j for i, j in edges}
    for i, j in edges:
        if early and j == last[i]:
            link(current[i][-1], 1)
        p = [state() for _ in range(layers)]
        q = [state() for _ in range(layers)]
        for k in range(layers):
            link(current[i][k], p[k][0])
            link(current[j][k], q[k][0])
            if k:
                link(current[i][k-1], q[k][0])
        current[i] = [b for a, b in p]
        current[j] = [b for a, b in q]
    if not early:
        for row in current:
            link(row[-1], 1)

    found = 0
    while True:
        pred = [None]*len(graph)
        pending = deque([0])
        pred[0] = (-1, 0)
        while pending and pred[1] is None:
            u = pending.popleft()
            for idx, (v, cap, _) in enumerate(graph[u]):
                if cap and pred[v] is None:
                    pred[v] = (u, idx)
                    pending.append(v)
        if pred[1] is None:
            return found
        v = 1
        while v:
            u, idx = pred[v]
            graph[u][idx][1] -= 1
            graph[v][graph[u][idx][2]][1] += 1
            v = u
        found += 1


def delta(n, m, degrees, avoid):
    ans, used = 0, 0
    for h in range(m+1):
        if degrees >> h & 1:
            ans = max(ans, avoid[h]-used)
            used += comb(m, h)
    return max(ans, n-used)


def audit(n, edges, m, seed):
    """对原表的每个子集，重建其内部斜率顺序并检查每一种次数集。"""
    avoid = [0]*(m+1)
    Ds = range(1 << (m+1))
    loss = [0]*len(Ds)
    bags = []
    checks = 0
    for mask in range(1, 1 << n):
        remap = {i: (mask % (1 << i)).bit_count() for i in range(n) if mask >> i & 1}
        k = len(remap)
        subset = [(remap[i], remap[j]) for i, j in edges if i in remap and j in remap]
        rows, pen, data = layered(k, subset, m, seed+mask)
        ref, longest = direct(k, subset, m, data)
        assert ref == rows
        for h in range(longest+1, m+1):
            avoid[h] = max(avoid[h], k)
        for D in Ds:
            loss[D] = max(loss[D], k-subrank(rows, m, D))
        for h in range(1, min(k-1, m)+1):
            nu = max_flow(k, subset, h, False)
            mu = max_flow(k, subset, h, True)
            assert subrank(rows, m, 1 << h) >= min(nu, comb(m, h))
            assert subrank(pen, m, 1 << h) >= min(mu, comb(m, h))
            if longest == h:
                simple = layered(k, subset, m, seed+mask, unit=True)[0]
                assert subrank(simple, m, 1 << h) >= min(nu, comb(m, h))
            bags.append((mask, h, nu, mu, k))
            checks += 1
    for _, h, nu, mu, k in bags:
        assert min(nu, mu) >= k-avoid[h]
    for D in Ds:
        assert loss[D] == delta(n, m, D, avoid), (m, n, D, loss[D], avoid)
    return len(Ds), checks, ((1 << n)-1)*len(Ds)


def test():
    totals = [0]*3
    groups = subsets = 0
    rng = Random(304917)
    for n in range(2, 9):
        for m in (2, 3, 4, 5):
            p = [(i, rng.randrange(10**7)) for i in range(n)]
            assert all((b[1]-a[1])*(c[0]-a[0]) != (c[1]-a[1])*(b[0]-a[0])
                       for a, b, c in combinations(p, 3))
            order = events(p)
            for rev in (False, True):
                res = audit(n, order[::-1] if rev else order, m, 12345+groups*1000)
                totals = [a+b for a, b in zip(totals, res)]
                groups += 1
                subsets += (1 << n)-1
    print(f'{groups} tables, {subsets} nonempty subsets, {totals[2]} ranks, '
          f'{totals[1]} pairs of flows, {totals[0]} maximum deficiency identities.')
    full = 0
    for name, p in example_set():
        n, m = len(p), len(max_convex(p))-1
        for rev in (False, True):
            order = events(p)
            rows, _, _ = layered(n, order[::-1] if rev else order, m)
            assert rank(rows) == n, (name, rev)
            full += 1
    print(f'Full row rank on {full} example directions.')


def main():
    ap = ArgumentParser(description=__doc__)
    ap.add_argument('--test', action='store_true')
    ap.add_argument('--load', type=Path)
    args = ap.parse_args()
    if args.test:
        test()
    if args.load:
        p = read_file(args.load)
        n, m = len(p), len(max_convex(p))-1
        if not 1 <= m <= 12:
            raise ValueError('仅用于 1 <= m <= 12 的小型例子')
        for rev in (False, True):
            order = events(p)
            rows, _, _ = layered(n, order[::-1] if rev else order, m)
            levels = [subrank(rows, m, 1 << h) for h in range(m+1)]
            accum = [subrank(rows, m, (2 << h)-1) for h in range(m+1)]
            print(f'N={n}, m={m}, reflected={rev}, grades={levels}, ranks={accum}')
    if not args.test and not args.load:
        ap.print_help()


if __name__ == '__main__':
    main()
