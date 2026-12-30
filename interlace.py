"""《任意层数的交错缺格》的直接构造。Python 3.9+，仅用标准库。
字母从 1 开始，表格方向 z -> x 是从压缩标号回到原标号。
"""
from argparse import ArgumentParser
from functools import lru_cache
from itertools import combinations, combinations_with_replacement
from random import Random


@lru_cache(None)
def words(h, d, l=1):
    if d < 0:
        return ()
    return tuple(combinations_with_replacement(range(l, h + 1), d))


def compatible(z, x, w, y):
    return any((a - b) * (s - t) > 0 for a, b, s, t in zip(x, y, z, w))


def step(z, x, q=1):
    return all(a <= b <= a + q for a, b in zip(z, x))


def zig(w, x):
    c = int(len(x) == len(w))
    return all(x[i] <= t + c and (i + 1 == len(x) or t <= x[i + 1])
               for i, t in enumerate(w))


def legal(h, d, plan, q=1, l=1):
    return (set(plan) <= set(words(h - q, d, l))
            and set(plan.values()) <= set(words(h, d, l))
            and all(step(z, x, q) for z, x in plan.items())
            and all(compatible(z, x, w, y)
                    for (z, x), (w, y) in combinations(plan.items(), 2)))


def extend(h, d, plan, l=1):
    """一个大格子的双射，键为 d 位短字或 d-1 位附加字。"""
    assert 1 <= l <= h
    assert legal(h, d, plan, l=l)
    if d == 0:
        return {(): ()}
    if h == l:
        return {(l,) * (d - 1): (l,) * d}
    low = {z[1:]: x[1:] for z, x in plan.items() if z[0] == l}
    high = {z: x for z, x in plan.items() if z[0] > l}
    swap = {x[1:] for z, x in plan.items() if z[0] == l and x[0] == l + 1}
    F = extend(h, d - 1, low, l)
    G = extend(h, d, high, l + 1)
    out = {(l,) + w: (l,) + t for w, t in F.items()}
    out.update(G)
    for w, x in out.items():
        if x[0] in (l, l + 1) and x[1:] in swap:
            out[w] = (2*l + 1 - x[0],) + x[1:]
    assert set(out) == set(words(h - 1, d, l)) | set(words(h, d - 1, l))
    assert len(out) == len(set(out.values()))
    assert set(out.values()) == set(words(h, d, l))
    assert all(out[z] == x for z, x in plan.items())
    assert all(zig(w, t) for w, t in out.items())
    return out


def several(m, d, q, plan):
    """键 (j,r) 指第 j 轮新出现的附加字，0 <= j < q。"""
    assert 1 <= q < m and d >= 1 and legal(m, d, plan, q)
    def at(z, j):
        return tuple(max(a, b-j) for a, b in zip(z, plan[z]))
    F = []
    for j in range(q):
        one = {at(z, j+1): at(z, j) for z in plan}
        assert len(one) == len(plan)
        F.append(extend(m-j, d, one))
    slots = {}
    for j in range(q):
        for r in words(m-j, d-1):
            t = r
            for i in range(j, -1, -1):
                t = F[i][t]
            assert all(t[i] <= a+j and (i+j+1 >= d or a <= t[i+j+1])
                       for i, a in enumerate(r))
            slots[j, r] = t
    assert len(slots) == len(set(slots.values()))
    assert set(slots.values()).isdisjoint(plan.values())
    assert len(slots) + len(words(m-q, d)) == len(words(m, d))
    return slots


def exhaustive(m, d, q):
    Z = words(m-q, d)
    choices = {z: [x for x in words(m, d) if step(z, x, q)] for z in Z}
    p = {}
    def visit(i):
        if i == len(Z):
            several(m, d, q, p)
            return 1
        z = Z[i]
        n = visit(i+1)
        for x in choices[z]:
            if all(compatible(z, x, w, y) for w, y in p.items()):
                p[z] = x
                n += visit(i+1)
                del p[z]
        return n
    return visit(0)


def random_plan(m, d, q, rng):
    images = words(m, d)
    S = rng.sample(words(m-q, d), min(len(words(m-q, d)), rng.randint(3, 16)))
    p = {}
    for z in S:
        options = [x for x in images if step(z, x, q)
                   and all(compatible(z, x, w, y) for w, y in p.items())]
        if options:
            p[z] = rng.choice(options)
    return p


def check_arrays(m, d, rng):
    # 任意给每对不同标号选一项严格增长的坐标，可以没有全序。
    X = list(words(m, d))
    rng.shuffle(X)
    X = X[:rng.randint(2, min(24, len(X)))]
    on = {(x, i) for x in X for i in range(d) if x[i] == 1}
    arcs = [(x, i, x, i+1) for x in X for i in range(d-1) if x[i] == x[i+1]]
    for x, y in combinations(X, 2):
        k = rng.choice([i for i in range(d) if x[i] != y[i]])
        u, v = (x, y) if x[k] < y[k] else (y, x)
        if all(abs(a-b) <= 1 for a, b in zip(x, y)):
            arcs.append((u, k, v, k))
    for _ in range(m*d):
        n = len(on)
        on.update((v, j) for u, i, v, j in arcs if (u, i) in on)
        if len(on) == n:
            break
    # 删去已到末层的点，原来的 0/1 标记仍能使用。
    keep = [x for x in X if (x, d-1) not in on or x[-1] < m]
    plan = {tuple(x[i]-1+int((x, i) in on) for i in range(d)): x for x in keep}
    assert len(plan) == len(keep)
    F = extend(m, d, plan)
    assert all(F[r] not in keep for r in words(m, d-1))


def examples():
    # 仅互异却不相容的反例。
    p = {(1, 1, 1): (1, 2, 2), (1, 1, 2): (2, 2, 3),
         (1, 2, 2): (1, 2, 3), (2, 2, 2): (2, 2, 2)}
    assert len(set(p.values())) == 4 and all(step(z, x) for z, x in p.items())
    assert not legal(3, 3, p)
    assert all(x in p.values() for x in words(3, 3) if zig((2, 2), x))
    # 未配短字不能强求只向上一步。
    p = {(1, 2): (2, 2), (2, 3): (2, 3), (3, 3): (3, 3)}
    assert legal(4, 2, p)
    assert all(x in p.values() for x in words(4, 2) if step((2, 2), x))
    print("F", sorted(extend(4, 2, p).items()))


def test():
    count = 0
    for m, d, q in [(2, d, 1) for d in range(1, 7)] + [
        (3, 2, 1), (3, 3, 1), (3, 4, 1), (4, 2, 1), (4, 2, 2),
        (4, 3, 2), (5, 2, 3), (6, 2, 4)
    ]:
        n = exhaustive(m, d, q)
        print((m, d, q), n, flush=True)
        count += n
    rng = Random(291227)
    runs = 0
    for m in range(3, 9):
        for d in range(1, 6):
            for _ in range(18):
                q = rng.randint(1, m-1)
                several(m, d, q, random_plan(m, d, q, rng))
                check_arrays(m, d, rng)
                runs += 1
    print("穷举方案", count, "随机方案与随机格子各", runs)


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("--test", action="store_true")
    if not __debug__:
        raise RuntimeError("请保留断言")
    examples()
    if cli.parse_args().test:
        test()
