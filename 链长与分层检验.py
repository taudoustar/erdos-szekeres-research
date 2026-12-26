"""《链长与分层》中的两个点集。Python 3.9+，不依赖求解器。"""
from math import comb
from itertools import combinations
from functools import lru_cache

P14 = [(0,1979),(382,1684),(1132,2031),(1226,1026),(1284,2036),
       (1285,2818),(1317,2652),(1318,0),(1455,1805),(1470,1805),
       (1471,2049),(1549,1736),(1775,2225),(2818,2818)]
P15 = [(0,368),(97,246),(101,239),(147,193),(148,186),(149,112),
       (156,119),(199,121),(200,105),(212,0),(261,183),(262,187),
       (287,180),(288,233),(368,368)]


def det(p, q, r):
    return (q[0]-p[0])*(r[1]-p[1]) - (q[1]-p[1])*(r[0]-p[0])


def convex(pts):
    def half(ordered):
        h = []
        for p in ordered:
            while len(h) >= 2 and det(h[-2], h[-1], p) <= 0:
                h.pop()
            h.append(p)
        return len(h)
    return half(pts)+half(reversed(pts))-2 == len(pts)


def mask(seq):
    return sum(1 << x for x in seq)


def tests(P):
    n = len(P)
    assert len({x for x, _ in P}) == n and P == sorted(P)
    assert all(det(*t) for t in combinations(P, 3))
    c = {k: sum(convex(t) for t in combinations(P, k)) for k in [5, 6]}
    assert c[5] and not c[6]
    print(n, "点的凸五边形、凸六边形个数", c[5], c[6])

    @lru_cache(None)
    def chains(edges, sign):
        if edges+1 > n:
            return ()
        return tuple(mask(I) for I in combinations(range(n), edges+1)
                     if all(sign*det(P[i], P[j], P[k]) > 0
                            for i, j, k in zip(I, I[1:], I[2:])))
    p, q = [next(t for t in range(n) if not chains(t+1, color))
            for color in [1, -1]]
    print("最长杯、帽的边数", p, q)
    if n == 14:
        assert (p, q) == (3, 3)
        for sign, count, hits in [(1, 86, 7), (-1, 51, 32)]:
            L = chains(3, sign)
            assert len(L) == count
            for d in (4, 5):
                covers = [seq for seq in combinations(range(n), d)
                          if all(mask(seq) & t for t in L)]
                assert len(covers) == (0 if d == 4 else hits)
                print("杯" if sign == 1 else "帽", len(L), "条。删", d,
                      "点的成功选择数", len(covers), "首个选择", covers[:1])
    else:
        assert (p, q) == (4, 3)

    # 一块覆盖 t 到 u（含两端），其中 u=t 或 t+1。
    m = 4
    full = (1 << n)-1
    assert n == sum(comb(m, t) for t in range(m-q, p+1))

    @lru_cache(None)
    def allowed(t, u):
        a, b = u, m-t
        forbidden = chains(a+1, 1) + chains(b+1, -1)
        return tuple(x for S in combinations(range(n), comb(a+b, a))
                     for x in [mask(S)] if all(x & y != y for y in forbidden))

    def divisions(t):
        if t > p:
            yield ()
            return
        for u in range(t, min(t+1, p)+1):
            for more in divisions(u+1):
                yield ((t, u),) + more

    count = []
    for blocks in divisions(m-q):
        ways = {0: 1}
        for t, u in blocks:
            nxt = {}
            for x, how_many in ways.items():
                for y in allowed(t, u):
                    if not x & y:
                        nxt[x | y] = nxt.get(x | y, 0) + how_many
            ways = nxt
        count.append(ways.get(full, 0))
        print("分块", blocks, "划分数", count[-1])
    if n == 15:
        assert count == [0]*5
    else:
        assert count[0] > 0 and count[1:] == [0, 0]


if __name__ == "__main__":
    tests(P14)
    tests(P15)
    print("全部核对通过。")

