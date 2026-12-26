"""检验“每个最大凸多边形只打掉首尾之一”的删点法。

用法：python endpoint_check.py
仅需 Python 3.10 及以上版本的标准库。点的编号从 1 开始。
"""
from collections import Counter
from functools import lru_cache
from itertools import combinations


POINTS = (
    (16384, 0), (0, 0), (244, 6306), (250, 6350), (276, 6341),
    (240, 6993), (239, 6996), (315, 7110), (5865, 4655), (233, 6999),
    (236, 7145), (223, 7299), (238, 7277), (206, 8089), (0, 16384),
)
N = len(POINTS)
ALL = (1 << N) - 1


def orient(i, j, k):
    x, y = POINTS[i]
    u, v = POINTS[j]
    a, b = POINTS[k]
    return (u-x)*(b-y) - (v-y)*(a-x)


def convex(subset):
    """各点都是极点，当且仅当每点都在一条有向支撑边上。"""
    for i in subset:
        if not any(all(orient(i, j, t) > 0 for t in subset if t != i and t != j)
                   for j in subset if j != i):
            return False
    return True


def mask(indices):
    return sum(1 << i for i in indices)


def prefixes():
    """严格直线可分的所有子集。将分割线移到经过两点的极限位置。"""
    pool = {0, ALL}
    for i, j in combinations(range(N), 2):
        base = mask(k for k in range(N) if orient(i, j, k) > 0)
        for extra in (0, 1 << i, 1 << j, (1 << i) | (1 << j)):
            s = base | extra
            pool.update((s, ALL ^ s))
    return pool


def orders(pool):
    nxt = {s: [i for i in range(N) if not (s >> i) & 1 and (s | (1 << i)) in pool]
           for s in pool}

    def visit(s, order):
        if s == ALL:
            yield order
        for i in nxt[s]:
            yield from visit(s | (1 << i), order + (i,))
    yield from visit(0, ())


def independent(order, polygons):
    # 每个凸五边形的首、尾两点连一条边。求该图的独立数。
    position = {p: k for k, p in enumerate(order)}
    graph = [0] * N
    for c in polygons:
        i = min(c, key=position.get)
        j = max(c, key=position.get)
        graph[i] |= 1 << j
        graph[j] |= 1 << i

    @lru_cache(None)
    def alpha(s):
        if not s:
            return 0
        v = (s & -s).bit_length() - 1
        rest = s ^ (1 << v)
        return max(alpha(rest), 1 + alpha(rest & ~graph[v]))
    result = alpha(ALL)
    alpha.cache_clear()
    return result


def main():
    if not all(orient(*t) for t in combinations(range(N), 3)):
        raise ValueError("Three points are collinear.")
    pentagons = [t for t in combinations(range(N), 5) if convex(t)]
    hexagons = sum(convex(t) for t in combinations(range(N), 6))
    pent_masks = [mask(t) for t in pentagons]
    candidates = (mask(t) for t in combinations(range(N), 8))
    good = [s for s in candidates if all(s & c != c for c in pent_masks)]
    pool = prefixes()
    hist = Counter(independent(o, pentagons) for o in orders(pool))
    print("Convex pentagons and hexagons:", len(pentagons), hexagons)
    print("Pentagon-free 8-subsets:", len(good))
    print("First example:", [i+1 for i in range(N) if (good[0] >> i) & 1])
    print("Strictly separable subsets:", len(pool))
    print("Orders with separable prefixes:", sum(hist.values()))
    print("Independence number and frequency:", sorted(hist.items()))
    actual = len(pentagons), hexagons, len(good), len(pool), dict(hist)
    if actual != (187, 0, 496, 212, {6: 154, 7: 2998}):
        raise AssertionError(actual)


if __name__ == "__main__":
    main()
