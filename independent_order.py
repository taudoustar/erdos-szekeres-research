"""64 点的整数坐标与全部直线投影顺序检验。

Python 3.9 或以上。需同一目录的 cluster_tree.py、cyclic_labels.py、convex_check.py。
python independent_order.py
python independent_order.py --save orders64.csv
"""

from argparse import ArgumentParser
from csv import writer
from fractions import Fraction
from itertools import combinations
from convex_check import max_convex, turn
from cluster_tree import measure


def example():
    scale = 10**14
    chunks = []
    c = (1, 2, 2500, 3750, 5000, 6250)
    for i in range(7):
        if i in (0, 6):
            chunks.append([(scale * i, scale * i * i)])
            continue

        def delta(A):
            u = 50 * sum(12**j for j in A)
            v = sum(c[j] * 12**j for j in A)
            return (
                scale * i + 4 * (v - u),
                scale * i * i + (4 * i - 1) * v - (4 * i + 25) * u,
            )

        def binary(F):
            # 返回依次排列的点、正链长度和负链长度。长度按边计。
            if len(F) == 1:
                return [delta(F[0])], 0, 0
            j = max(k for k in range(6) if len({k in A for A in F}) == 2)
            L, p, q = binary([A for A in F if j not in A])
            R, r, s = binary([A for A in F if j in A])
            assert all(turn(a, b, c) > 0 for a, b in combinations(L, 2) for c in R)
            assert all(turn(a, b, c) < 0 for a in L for b, c in combinations(R, 2))
            return L + R, max(p + 1, r), max(q, s + 1)

        A, p, q = binary(list(combinations(range(6), 6 - i)))
        assert (p, q) == (i, 6 - i)
        assert A == sorted(A, key=lambda p: i * p[0] - p[1])
        chunks.append(A)
    return chunks


def verify(Z):
    assert [len(L) for L in Z] == [1, 6, 15, 20, 15, 6, 1]
    for i, P in enumerate(Z):
        # x' = i x − y, y' = x。行列式为 1。
        ranked = [(i * x - y, x) for x, y in P]
        assert all(a[0] < b[0] for a, b in zip(ranked, ranked[1:]))
        p, q, k = measure(ranked)
        if len(P) > 1:
            assert (p, q, k) == (i, 6 - i, 6)
        for a, b in combinations(P, 2):
            for j, B in enumerate(Z):
                if i != j:
                    assert all(turn(a, b, c) * (j - i) > 0 for c in B)
    for A, B, C in combinations(Z, 3):
        assert all(turn(a, b, c) > 0 for a in A for b in B for c in C)
    P = [v for A in Z for v in A]
    poly = max_convex(P)
    assert len(poly) == 7
    print("最大凸集的一个例子（从 1 起编号）", poly)
    return P


def orders(P):
    S = sorted(
        set(Fraction(b - y, a - x) for (x, y), (a, b) in combinations(P, 2) if x != a)
    )
    A = [S[0] - 1] + [
        Fraction(a.numerator + b.numerator, a.denominator + b.denominator)
        for a, b in zip(S, S[1:])
    ]
    if len(set(x for x, y in P)) < len(P):
        A.append(S[-1] + 1)
    for o in A:
        yield o, sorted(
            range(len(P)), key=lambda i: o.denominator * P[i][1] - o.numerator * P[i][0]
        )


def pairs(P):
    n = len(P)
    return [
        [
            sum(1 << k for k, c in enumerate(P) if turn(a, b, c) > 0) if i != j else 0
            for j, b in enumerate(P)
        ]
        for i, a in enumerate(P)
    ]


def nblocks(T, O, full):
    """返回第一层分组的一个最短方案，组为左闭右开区间。"""

    n = len(O)
    mask = (1 << n) - 1
    cum = [0]
    for i in O:
        cum.append(cum[-1] | 1 << i)
    mp = [None] * (n + 1)
    mp[0] = []
    for i in range(n):
        a = O[i]
        if mp[i + 1] is None or len(mp[i + 1]) > len(mp[i]) + 1:
            mp[i + 1] = mp[i] + [(i, i + 1)]
        if i == n - 1:
            break
        B = cum[i]
        x = T[a][O[i + 1]]
        # 左边的外点都在同一侧。C 是右边的外点，D 是全部外点。
        if (x & B) not in (0, B):
            continue
        for j in range(i + 2, n + 1):
            if i == 0 and j == n:
                break
            if mp[j] is not None and len(mp[j]) <= len(mp[i]) + 1:
                continue
            C = mask ^ cum[j]
            D = B | C
            q = x & D
            if q != B and q != C:
                continue
            if not all(T[g][h] & D == q for g, h in combinations(O[i:j], 2)):
                continue
            if full:
                E = mask ^ D
                if any(
                    T[g][h] & E not in (0, E) for g, h in combinations(O[:i] + O[j:], 2)
                ):
                    continue
            mp[j] = mp[i] + [(i, j)]
    return mp[n]


def minimum(P):
    T = pairs(P)
    M = [len(P) + 1] * 2
    n = 0
    for c, O in orders(P):
        n += 1
        for full in range(2):
            B = nblocks(T, O, full)
            M[full] = min(M[full], len(B))
    print("方向区间数", n)
    print("只检验重复组的最少组数", M[0])
    print("再检验外面两点的最少组数", M[1])
    assert n == 1806 and M == [24, 33]


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--save")
    args = parser.parse_args()
    P = verify(example())
    minimum(P)
    if args.save:
        with open(args.save, "w", newline="", encoding="utf-8") as f:
            w = writer(f)
            w.writerow(["x", "y"])
            w.writerows(P)
