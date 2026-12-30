"""分块选择与外积线性相关。直接运行，不需要第三方包。"""
from itertools import combinations, product
from math import comb

from convex_check import hull, turn
from sign_sweeps import ranks as sweep_ranks


A = [(-667, 636), (-151, 48), (-148, -639), (-26, -6), (-24, -258),
     (-23, -242), (39, -74), (47, -171), (49, -180), (50, -82),
     (76, 533), (780, 436)]
B = [(-351, -153), (-61, -11), (-57, -20), (-53, -93), (-13, 355),
     (5, 23), (10, 112), (25, -46), (26, 147), (27, -103),
     (33, -151), (37, 91), (372, -151)]
C = [(-2548, 1699), (-986, -195), (-962, -231), (-953, -374), (220, 590),
     (269, -190), (288, 23), (389, -773), (393, 1029), (394, -2111),
     (429, -2806), (431, 843), (656, -191), (1980, 2686)]


def triples(points):
    assert all(a[0] < b[0] for a, b in zip(points, points[1:]))
    det = {t: turn(*(points[j] for j in t)) for t in combinations(range(len(points)), 3)}
    assert all(det.values())
    return {t: 1 if s > 0 else -1 for t, s in det.items()}


def labels(points):
    n = len(points)
    z = triples(points)
    inc, dec, out = {}, {}, {}
    for i, j in combinations(range(n), 2):
        for sign, table in [(1, inc), (-1, dec)]:
            table[i, j] = 1 + max((table[k, i] for k in range(i) if z[k, i, j] == sign),
                                  default=0)
    for i, j in reversed(list(combinations(range(n), 2))):
        out[i, j] = 1 + max((out[j, k] for k in range(j+1, n) if z[i, j, k] < 0), default=0)
    p, q = max(inc.values()), max(dec.values())
    assert max(out.values()) == q

    def from_rows(rows):
        return [tuple(k for k in range(1, p+q+1)
                      if k not in {v+i for i, v in enumerate(row)}) for row in rows]

    def apply(color):
        return from_rows([tuple(1+max((inc[i, j] for i in range(j) if color[i, j] <= c),
                                      default=0) for c in range(1, q+1)) for j in range(n)])

    m, d, rows, _, _, _ = sweep_ranks(z, n)
    assert (m-1, d) == (p, q)
    return p, q, [apply(out), apply({e: q+1-v for e, v in dec.items()}), from_rows(rows)]


def transversals(blocks):
    return {tuple(sorted(w)) for parts in combinations(blocks, len(blocks)-1)
            for w in product(*parts)}


def matrix_rank(labels, n, modulus=1000003):
    # alpha_i=i (i<n)，alpha_n 使总和为零。v 为全一向量。
    alpha = [0]+list(range(1, n))+[-n*(n-1)//2]
    assert sum(alpha) == 0
    pivots = {}
    for subset in labels:
        v = {}
        for i in range(1, n+1):
            k = sum(x < i for x in subset)
            t = tuple(sorted(set(subset) ^ {i}))
            v[t] = (-1)**k * (alpha[i] if i in subset else 1) % modulus
        while v:
            col = min(v)
            if col not in pivots:
                scale = pow(v[col], -1, modulus)
                pivots[col] = {k: a*scale % modulus for k, a in v.items()}
                break
            coeff = v[col]
            for k, u in pivots[col].items():
                t = (v.get(k, 0)-coeff*u) % modulus
                if t:
                    v[k] = t
                else:
                    v.pop(k, None)
    return len(pivots)


def test():
    if not __debug__:
        raise RuntimeError("核验需要启用断言")
    cases = [(A, ((1,), (2, 4), (3, 5), (6,)), [11, 12, 12]),
             (B, ((1, 4), (2,), (3, 5), (6,)), [13, 12, 12]),
             (C, ((1, 4), (2,), (3, 5), (6,)), [14, 13, 13])]
    for pts, blocks, expected in cases:
        p, q, sets = labels(pts)
        assert (p, q) == (3, 3)
        assert all(len(set(s)) == len(pts) for s in sets)
        assert not any(len(hull(s)) == 6 for s in combinations(pts, 6))
        pentagons = sum(len(hull(s)) == 5 for s in combinations(pts, 5))
        assert pentagons
        bad = transversals(blocks)
        assert len(bad) == 12
        r = [matrix_rank(w, 6) for w in sets]
        assert r == expected
        for w, k in zip(sets, r):
            if k < len(pts):
                assert bad <= set(w)
                for x in bad:
                    assert matrix_rank(bad-{x}, 6) == 11
        print(len(pts), "点，五边形", pentagons, "六边形 0，三种秩", r)
        print("一组相关标号", " ".join("".join(map(str, x)) for x in sets[r.index(min(r))]))
    count = 0
    for n in range(4, 10):
        for p in range(2, n-1):
            rank = matrix_rank(combinations(range(1, n+1), p), n)
            assert rank == comb(n, p)-comb(n-2, p-1)
            for cuts in combinations(range(1, n), p):
                blocks = [range(a+1, b+1) for a, b in zip((0,)+cuts, cuts+(n,))]
                support = transversals(blocks)
                assert matrix_rank(support, n) == len(support)-1
                count += 1
    print("连续分段矩阵", count)


if __name__ == "__main__":
    test()
