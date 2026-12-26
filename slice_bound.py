"""《固定元素降维》数值及局部核验。需要同目录的 box_bound.py，仅用标准库。
python slice_bound.py
python slice_bound.py 100 4
python slice_bound.py --test
"""

from argparse import ArgumentParser
from itertools import combinations, product
from math import comb
from typing import NamedTuple

from box_bound import boxes, corners, intervals, tag, bound


def F(k, M):
    """《终点方盒》的递推，利用 D_j(t+1)-D_j(t) 的前缀和。"""
    row = [0] + [1] * M
    for j in range(2, k + 1):
        new = []
        s = b = 0
        for t in range(M + 1):
            if t >= j:
                # 对价格 p 的前缀求总费用。首 p 层件数为 C(t,j)-C(t-p,j)。
                def count(p):
                    return comb(t, j) - comb(t - p, j)

                def cost(p):
                    return (t - j + 1) * count(p) - j * (
                        comb(t, j + 1) - comb(t - p, j + 1)
                    )

                lo, hi = 0, t - j + 2
                while lo + 1 < hi:
                    mid = (lo + hi) // 2
                    if cost(mid) <= b:
                        lo = mid
                    else:
                        hi = mid
                new.append(min(comb(t, j), count(lo) + (b - cost(lo)) // (lo + 1)))
            else:
                new.append(0)
            s += row[t]
            b += s
        row = new
    return row[M]


class Report(NamedTuple):
    m: int
    d: int
    n: int
    conjectured: int
    slices: int
    boxes: int
    cups_caps: int


def report(m, d):
    if m < 3 or d < 3:
        raise ValueError("m,d 均须至少为 3")
    M = m + d - 2
    k = d - 1
    A = comb(d, 2)
    B = comb(M, k)
    T = comb(M, d)
    price = k * F(k, M) + F(k, M - 1) + (k - 1) * (F(k, M - 2) + comb(M - 2, k - 1))
    saving = max(0, (k * B - price + A - 1) // A)
    box = (B - F(k, M) + d - 1) // d
    return Report(
        m, d, M + 1, T + comb(M - 1, d - 2), T + B - saving, T + B - box, T + B
    )


def slice_test(m, d):
    M = m + d - 2
    k = d - 1
    lift = endpoints = 0
    seen = {}
    for K in combinations(range(1, M + 1), d - 2):
        f = [None] + [i for i in range(1, M + 2) if i not in K]

        def J(x, y):
            return tuple(sorted(K + (f[x], f[y])))

        def rho(i, x):
            return f[x] - x + i

        for x, y in combinations(range(1, m + 2), 2):
            V = J(x, y)
            seen[V] = seen.get(V, 0) + 1
            for a, b in product((-1, 0, 1), repeat=2):
                if not 1 <= x + a < y + b <= m + 1 or not (a > 0 or b > 0):
                    continue
                W = J(x + a, y + b)
                actual = [i for i in range(1, d + 1) if V[i - 1] < W[i - 1]]
                pred = []
                for i, (v, w) in enumerate(((x, x + a), (y, y + b)), 1):
                    if w > v:
                        pred.extend(range(rho(i, v), rho(i, w) + 1))
                assert pred == actual
                assert all(V[i - 1] + 1 == W[i - 1] for i in pred)
                lift += 1
        for t in range(1, m + 1):
            I = J(t, m + 1)[:-1]
            u = tag(I)
            assert tag(J(t, m + 1)) == u + (m,)
            if 1 in I:
                continue
            idx = I.index(f[t])
            for s in (t - 1, t):
                assert 1 <= s <= m
                actual = tag(J(1, s + 1))
                predicted = (1,) + tuple(
                    x - 1 + int(s == t and j >= idx and x == u[idx])
                    for j, x in enumerate(u)
                )
                assert actual == predicted
                endpoints += 1
    assert len(seen) == comb(M + 1, d)
    assert all(v == (k if S[-1] == M + 1 else comb(d, 2)) for S, v in seen.items())
    return lift, endpoints


def bridge_test(m, d):
    M = m + d - 2
    k = d - 1
    checked = 0
    for i in range(k):
        delta = [int(j == i) for j in range(k)]

        def start(z):
            return (1,) + tuple(x - 1 + e for x, e in zip(z, delta))

        def end(z):
            return z + (m,)

        def unpack(z):
            return tuple(x + 1 + int(j > i) for j, x in enumerate(tag(z)))

        L = M - 1 - int(i < k - 1)
        for a, b in boxes(k, L):
            u, v = unpack(a), unpack(b)
            pool = {unpack(z) for z in corners(a, b)}
            Q, x = start(v), end(u)
            for bridge in intervals(Q, x):
                h = bridge[0]
                w = v[: h - 1] + u[h - 1 :]
                assert w in pool
                p = [start(w)]
                for j in range(k - 1, h - 2, -1):
                    r = w[:j] + v[j:]
                    assert r in pool
                    p.append(start(r))
                assert p[-1] == Q
                p.append(x)
                for j in range(h - 2, -1, -1):
                    r = u[:j] + w[j:]
                    assert r in pool
                    p.append(end(r))
                assert len(p) == d + 1 and p[-1] == end(w)
                edges = []
                for j, (s, t) in enumerate(zip(p, p[1:])):
                    if j == d - h:
                        bnd = bridge
                    else:
                        (bnd,) = intervals(s, t)
                    edges.append(bnd)
                assert [c for c, _, _ in edges] == list(range(d, 0, -1))
                assert all(r[1] >= s[2] for r, s in zip(edges, edges[1:]))
                checked += 1
    return checked


def tests():
    if not __debug__:
        raise RuntimeError("请保留断言")
    from box_bound import F as original

    n = a = b = c = 0
    for k in range(1, 13):
        for M in range(k, k + 100):
            assert F(k, M) == original(k, M), (k, M, F(k, M), original(k, M))
            n += 1
    for m in range(3, 9):
        for d in range(3, 8):
            j, l = slice_test(m, d)
            a += j
            b += l
            c += bridge_test(m, d)
            R = report(m, d)
            assert R.conjectured <= R.slices
            assert R.boxes == bound(m, d).upper
    print("递推、局部步、首尾、桥色", n, a, b, c)


if __name__ == "__main__":
    parse = ArgumentParser(description=__doc__)
    parse.add_argument("args", nargs="*", type=int)
    parse.add_argument("--test", action="store_true")
    r = parse.parse_args()
    if r.test:
        tests()
    elif r.args:
        if len(r.args) != 2:
            parse.error("例如 python slice_bound.py 100 3")
        print(report(*r.args))
    else:
        print(*Report._fields)
        for d in (3, 4, 5):
            for m in (20, 50, 100, 200, 1000, 10000):
                print(*report(m, d))
