"""分段切口的补全、纤维及共端点验算。Python 3.10+，只用标准库。"""
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, product
from math import comb
from random import Random

from block_exterior import A, B, C, triples
from sign_sweeps import ranks, tables


@lru_cache(None)
def grid(p, k):
    return tuple(combinations_with_replacement(range(p+1), k))


def shifted(b, j):
    return tuple(x+int(i >= j) for i, x in enumerate(b, 1))


def image(a, c):
    return tuple(x-int(i >= c) for i, x in enumerate(a, 1))


def law(p, q, colors):
    for a, c in colors.items():
        z = (0,)+a+(p,)
        if not 1 <= c <= q or z[c-1] >= z[c]:
            return False
        for b, r in colors.items():
            if c >= r:
                continue
            # 如果差异局限在 [c, r-1]，并从 a 到 b 交错递增，则不允许 c<r。
            if a[:c-1] == b[:c-1] and a[r-1:] == b[r-1:] and all(
                    z[i] <= b[i-1] <= z[i+1] for i in range(c, r)):
                return False
    return True


def complete(p, q, known):
    """由已知的真值出发，应用三种蕴含，取最小闭包。"""
    G = grid(p, q-1)
    assert law(p, q, known)
    true = {(a, known.get(a, q)) for a in G}
    todo = list(true)
    while todo:
        a, i = todo.pop()
        z = (0,)+a+(p,)
        edges = []
        if i < q:
            edges.append((a, i+1))
        if i > 1 and z[i-1] == z[i]:
            edges.append((a, i-1))
        if i < q and z[i] < z[i+1]:
            edges.append((a[:i-1]+(z[i]+1,)+a[i:], i))
        for item in edges:
            if item not in true:
                todo.append(item)
                true.add(item)
    full = {a: min(i for i in range(1, q+1) if (a, i) in true) for a in G}
    assert all(full[a] == c for a, c in known.items())
    assert law(p, q, full)
    return full


def direct(p, q, known):
    result = {}
    for a in grid(p, q-1):
        z = (0,)+a+(p,)
        for i in range(1, q+1):
            if z[i] == p:
                result[a] = i
                break
            for d, h in known.items():
                v = (0,)+d+(p,)
                if h <= i and d[:h-1] == a[:h-1] and d[i:] == a[i:] and all(
                        v[j] <= z[j] <= v[j+1] for j in range(h, i+1)):
                    result[a] = i
                    break
            if a in result:
                break
    return result


def check(p, q, known):
    full = complete(p, q, known)
    assert full == direct(p, q, known)
    fibers = {b: [] for b in grid(p-1, q-1)}
    paths = set()
    for a, j in full.items():
        b = image(a, j)
        assert a == shifted(b, j)
        fibers[b].append(j)
    for b, js in fibers.items():
        assert js
        changes = []
        for i in range(1, q):
            if full[shifted(b, i)] <= i < full[shifted(b, i+1)]:
                changes.append(i)
                item = b[:i-1]+tuple(x+1 for x in b[i:])
                assert item not in paths
                paths.add(item)
        assert len(js) == 1+len(changes)
    assert paths == set(grid(p, q-2))
    # 按移动开头的 V 分解全部切口，记录顶点，核对并集与不重复。
    used = set()
    for b in fibers:
        x = (0,)+b
        while True:
            assert x not in used
            used.add(x)
            if x[0]:
                break
            x = x[1:]+(p,)
        assert x[-1] == p
    assert used == {x for x in grid(p, q) if not x[0] or x[-1] == p}
    return fibers


def legs(p, a, c):
    """构造与切口 a、选中行 c 对应的杯帽。点的名称是 R 数列。"""
    q = len(a)+1
    b = image(a, c)
    X = [(0,)+shifted(b, j) for j in range(q, c-1, -1)]
    Y = [shifted(b, j)+(p,) for j in range(c, 0, -1)]
    cap = X+Y
    assert len(set(cap)) == q+1
    # 每次增加一个坐标，唯有 X 到 Y 的中间边可能同时增加多项。
    for i, (x, y) in enumerate(zip(cap, cap[1:])):
        s = q-1-i
        assert x[s] < y[s]
        if s != c-1:
            assert y[s] == x[s]+1
            assert x[:s]+x[s+1:] == y[:s]+y[s+1:]
        if i:
            assert cap[i-1][s+1]+1 >= y[s]
    common_v = [v+i+2 for i, v in enumerate(b)]
    cup = []
    for t in range(1, p+q+1):
        if t not in common_v:
            cup.append(tuple(x-i-1 for i, x in enumerate(sorted(common_v+[t]))))
    assert len(cup) == p+1 and (cap[0], cap[-1]) == (cup[0], cup[-1])
    assert set(cup) & set(cap) == {cap[0], cap[-1]}
    last = 0
    for x, y in zip(cup, cup[1:]):
        assert all(r <= s for r, s in zip(x, y))
        options = [k for k in range(q) if x[k] < y[k]]
        assert options[0] >= last
        last = options[-1]
    # 重新从 a 的字求分块，每个点都必须从不同块中抽取 p 个 H。
    vpos = {r+i+1 for i, r in enumerate(a)}
    cuts = [j for j in range(1, p+q) if j not in vpos]
    for r in cup+cap:
        V = {x+i+1 for i, x in enumerate(r)}
        assert len({sum(s < k for s in cuts) for k in range(1, p+q+1) if k not in V}) == p
    return cup, cap


def sample(n, z):
    m, q, rows, cols, up, _ = ranks(z, n)
    p = m-1
    if q < 2:
        return
    pos = {tuple(v-1 for v in r): i for i, r in enumerate(rows)}
    K = {}
    for x, i in pos.items():
        if x[0]:
            continue
        a = x[1:]
        j = pos.get(a+(p,))
        if j is None:
            continue
        assert i < j
        K[a] = cols[i, j]
        for line, sign in zip(legs(p, a, K[a]), [1, -1]):
            if all(y in pos for y in line):
                indices = [pos[y] for y in line]
                assert indices == sorted(indices)
                assert all(z[e] == sign for e in zip(indices, indices[1:], indices[2:]))
    check(p, q, K)


def main():
    if not __debug__:
        raise RuntimeError("需要启用断言")
    counts = []
    for p, q in [(2, 2), (3, 2), (2, 3), (3, 3), (2, 4)]:
        G = grid(p, q-1)
        options = []
        for a in G:
            z = (0,)+a+(p,)
            options.append([0]+[i for i in range(1, q+1) if z[i-1] < z[i]])
        count = 0
        for values in product(*options):
            known = {a: c for a, c in zip(G, values) if c}
            if law(p, q, known):
                check(p, q, known)
                count += 1
        counts.append(count)
        print(p, q, count)
    print("全部可行的部分表", sum(counts))
    rng = Random(7253)
    hits = 0
    for p in range(1, 8):
        for q in range(2, 8):
            if p+q > 11:
                continue
            for a in grid(p, q-1):
                z = (0,)+a+(p,)
                for c in range(1, q+1):
                    if z[c-1] < z[c]:
                        legs(p, a, c)
                        hits += 1
            for _ in range(4):
                h = rng.randint(1, p)
                check(p, q, {a: next(j for j, t in enumerate(a+(p,), 1) if t >= h)
                             for a in grid(p, q-1) if rng.randrange(3)})
    print("两条链", hits)
    cases = 0
    for n in range(3, 8):
        for z in tables(n):
            sample(n, z)
            cases += 1
    for pts in [A, B, C]:
        sample(len(pts), triples(pts))
    print("转向表", cases, "平面例子 3")


if __name__ == "__main__":
    main()
