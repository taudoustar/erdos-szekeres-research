"""《多色格点引理》的构造与复核。与 laced_cups.py 放在同一目录。
python multicolor.py --random 240 --exhaustive 5
只使用 Python 3.9+ 标准库。请勿使用 -O。
"""
import argparse
from itertools import combinations, combinations_with_replacement, product
from math import comb
from random import Random
from laced_cups import Network


def ranking(n, edges, d):
    """以 v 结束、颜色不减、末边颜色至多 i 的最长点列的点数。"""
    t = [[1]*d for _ in range(n)]
    for v in range(n):
        for u in range(v):
            i = edges[u, v]-1
            t[v][i] = max(t[v][i], t[u][i]+1)
        for i in range(1, d):
            t[v][i] = max(t[v][i-1], t[v][i])
    return [tuple(x) for x in t]


def geometry(P):
    """给定按横坐标排列的整点，以从每条边出发的最长帽的边数为颜色。"""
    assert all(p[0] < q[0] for p, q in zip(P, P[1:]))
    def det(a, b, c):
        p, q, r = P[a], P[b], P[c]
        return (q[0]-p[0])*(r[1]-p[1])-(q[1]-p[1])*(r[0]-p[0])
    n = len(P)
    assert all(det(*tr) for tr in combinations(range(n), 3))
    col = {}
    for a in range(n-1, -1, -1):
        for b in range(a+1, n):
            col[a, b] = 1+max((col[b, c] for c in range(b+1, n)
                                if det(a, b, c) < 0), default=0)
    return col, det


def utility(kind, m, d):
    # 单坐标方式使用 1 到 d-1 的整数，其他方式使用 g 的字符串名。
    if isinstance(kind, int):
        assert 1 <= kind < d
        return None, lambda a: a[kind-1]
    g = {
        "sum": lambda x: x,
        "small": lambda x: -(d+1)**(m+1-x),
        "large": lambda x: (d+1)**x,
        "square": lambda x: x*x,
    }[kind]
    return g, lambda a: sum(g(x) for x in a)


def shifted(t, h, F, g, kind):
    """返回满足压缩方程的像。对整数 g 用两倍阈值，避免浮点数。"""
    d = len(t)
    if g is None:
        # 先解两条相邻的方程，再解其余各式。
        a, b = kind-1, kind
        for u, v in product(range(2), repeat=2):
            cut = [F(t[b]+v)]*kind + [F(t[a]+u)]*(d-kind)
            z = tuple(int(H > s) for H, s in zip(h, cut))
            if z[a] == u and z[b] == v:
                x = tuple(T-1+Z for T, Z in zip(t, z))
                if all(i <= j for i, j in zip(x, x[1:])):
                    return x
        raise AssertionError("未找到相邻坐标的不动点")
    ix = range(d)
    delta = [g(T+1)-g(T) for T in t]
    coef = []
    for i in ix:
        c = sum(g(t[j]) for j in ix if j != i)
        values = {0}
        for j in ix:
            if j != i:
                values |= {s+delta[j] for s in values}
        # 阈值取最后一个使 z_i=1 的增量值再加 1/2。
        base = max((s for s in values if h[i] > F(c+s)), default=-1)
        coef.append((2*base+1)*delta[i])

    def twice(z):
        return sum(a*b for a, b in zip(coef, z)) - 2*sum(
            delta[i]*delta[j]*z[i]*z[j] for i, j in combinations(ix, 2))
    choices = product((0, 1), repeat=d)
    # 并列时取字典序最小的 z，等值区段内 0 自动排在 1 前面。
    z = max(choices, key=twice)
    x = tuple(T-1+Z for T, Z in zip(t, z))
    for i in ix:
        s = sum(g(x[j]+1) for j in ix if i != j)
        assert z[i] == int(h[i] > F(s))
    return x


def construct(t, edges, m, kind="sum"):
    """t 是按点的全序排列的坐标元组。返回路径、尾首配对和压缩后的点。"""
    n, d = len(t), len(t[0])
    assert m >= 2 and d >= 2 and len(set(t)) == n
    for a in t:
        assert len(a) == d and 1 <= a[0] <= a[-1] <= m
        assert a == tuple(sorted(a))
    g, key = utility(kind, m, d)
    arcs = []
    for u, a in enumerate(t):
        for i in range(d):
            x = 2*(d*u+i)
            arcs.append((x, x+1, 0, True))
            if i and a[i] == a[i-1]:
                arcs.append((x-1, x, 0, False))
    for u, v in combinations(range(n), 2):
        a, b = t[u], t[v]
        i = edges[u, v]-1
        assert 0 <= i < d and a[i] < b[i]
        if all(abs(x-y) <= 1 for x, y in zip(a, b)):
            arcs.append((2*(d*u+i)+1, 2*(d*v+i), 0, False))
    for u, a in enumerate(t):
        if a[-1] == m:
            for v, b in enumerate(t):
                if b[0] == 1 and key(a[:-1]) <= key([j+1 for j in b[1:]]):
                    arcs.append((2*d*(u+1)-1, 2*d*v, 1, False))
    class Flow:
        size = 2*n*d
        def __init__(self):
            self.arcs = arcs
            self.used = [0]*len(arcs)
            self.m = n  # 返回次数的安全上界
        optimize = Network.optimize
    net = Flow()
    h, f = net.optimize()
    left = [0]*net.size
    drops = 0
    paid, states, pairs = set(), set(), []
    nxt = {}
    for (x, y, w, finite), a in zip(arcs, net.used):
        assert a in (0, 1)
        left[x] -= a
        left[y] += a
        if not a or not finite:
            assert h[y] >= h[x]+w
        if a:
            assert h[y] <= h[x]+w
            if finite:
                states.add(x//2)
                if h[x] > h[y]:
                    paid.add(x//(2*d))
                    drops += h[x]-h[y]
            elif w:
                pairs.append((x//(2*d), y//(2*d)))
            else:
                assert x//2 not in nxt
                nxt[x//2] = y//2
    assert not any(left) and len(paid) <= f == drops == len(pairs)
    kept = sorted(set(range(n))-paid)
    end = [(key(t[v][:-1]), h[2*(v*d+d-1)]) for v in kept if t[v][-1] == m]
    def F(y):
        return max((b for a, b in end if a <= y), default=-1)
    images = {}
    for v in kept:
        a = t[v]
        H = h[2*v*d:2*(v+1)*d:2]
        if a[0] == 1:
            assert H[0] > F(key([j+1 for j in a[1:]]))
        x = shifted(a, H, F, g, kind)
        assert 1 <= x[0] <= x[-1] < m and tuple(sorted(x)) == x
        assert x not in images.values()
        images[v] = x
    assert len(images) == len(kept) <= comb(m+d-2, d)
    assert f >= n-comb(m+d-2, d)
    paths = []
    for b, a in sorted(pairs, key=lambda p: p[1]):
        assert key(t[b][:-1]) <= key([j+1 for j in t[a][1:]])
        s, p = a*d, [a]
        while True:
            states.remove(s)
            if s not in nxt:
                assert s % d == d-1 and t[s//d][-1] == m
                break
            u, i = divmod(s, d)
            s = nxt[s]
            v, j = divmod(s, d)
            if u == v:
                assert j == i+1 and t[u][i] == t[v][j]
            else:
                assert u < v and i == j == edges[u, v]-1
                assert t[u][i]+1 == t[v][j]
                assert all(abs(x-y) <= 1 for x, y in zip(t[u], t[v]))
                p.append(v)
        assert len(p) == m
        color = [edges[x, y] for x, y in zip(p, p[1:])]
        assert color == sorted(color)
        paths.append(p)
    assert not states and sorted(b for b, a in pairs) == sorted(p[-1] for p in paths)
    return paths, pairs, images


def main():
    from 链长与分层检验 import P14
    opt = argparse.ArgumentParser()
    opt.add_argument("--random", type=int, default=0)
    opt.add_argument("--exhaustive", type=int, default=0)
    args = opt.parse_args()
    col, angle = geometry(P14)
    t = ranking(14, col, max(col.values()))
    assert len(t[0]) == 3 and max(p[-1] for p in t) == 4
    for name in ("small", "large", "sum", "square", 1, 2):
        paths, pairs, images = construct(t, col, 4, name)
        assert all(angle(*a) > 0 for p in paths for a in zip(p, p[1:], p[2:]))
        print("14 点", name, "路径数", len(paths), "压缩保留点数", len(images))
        if name == "small":
            print("路径", paths, "尾首配对", pairs)
    for n in range(2, args.exhaustive+1):
        pairs = list(combinations(range(n), 2))
        for k, labels in enumerate(product((1, 2, 3), repeat=len(pairs))):
            edges = dict(zip(pairs, labels))
            t = ranking(n, edges, 3)
            m = max(a[-1] for a in t)
            construct(t, edges, m, ("small", "large", "sum", "square", 1, 2)[k % 6])
        print(n, "点的全部", 3**len(pairs), "种三色标号通过。")
    rng = Random(20261225)
    for _ in range(args.random):
        d = rng.randint(2, 6)
        m = rng.randint(2, 9 if d <= 3 else 5 if d == 4 else 4)
        cells = list(combinations_with_replacement(range(1, m+1), d))
        n = rng.randint(comb(m+d-2, d)+1, len(cells))
        t = rng.sample(cells, n)
        weights = [rng.randint(1, 10) for _ in range(d)]
        t.sort(key=lambda item: sum(x*y for x, y in zip(item, weights)))
        edges = {(a, b): rng.choice([i+1 for i in range(d) if t[a][i] < t[b][i]])
                 for a, b in combinations(range(n), 2)}
        construct(t, edges, m, rng.choice(["small", "large", "sum", "square",
                                           *range(1, d)]))
    if args.random:
        print(args.random, "组 2 至 6 维的随机格点通过。")
    print("全部核对通过。")


if __name__ == "__main__":
    main()
