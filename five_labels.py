"""m=5,d≥5 的逐坐标配对反例，无需第三方库。默认复核 d=5,6,7,8。"""

from itertools import combinations_with_replacement, combinations, product
from math import comb
from argparse import ArgumentParser

data = """
1111111111 1111211111 1112211211 1111311121 1112311121 1122211222
1111411121 1222231112 1112411151 1122311112 1113311155 1123311122
1222331143 1223331144 1133311113 1122446124 1113411158 1123436158
1233341111 1333341111 2222244444 2222344444 2223344444 1114466655
1133466116 1222466667 1124455655 1223437764 2234435411 1144488444
2335512211 1344485226 1345585322 1155588444 2355515333 2444415555
3333333444 3333511111 3334511111 3344511111 3335533711 3345523711
3444423333 2445515555 4444423333 3444513333 4444533333 3445566755
3355544777 2455575777 2555576666 4445566666 3455576777 3555577777
4455577777 4555577777 5555577777
"""


def example(d):
    if d < 5:
        raise ValueError("需要 d≥5")
    if d == 5:
        return [(tuple(map(int, u[:5])), tuple(map(int, u[5:]))) for u in data.split()]
    P = example(d - 1)
    M = max(max(h) for t, h in P) + 1
    return [((1,) + t, ((h[0] if t[0] == 1 else M),) + h) for t, h in P] + [
        (v, (M,) * d) for v in combinations_with_replacement((2, 3, 4), d)
    ]


def check(d):
    if not __debug__:
        raise RuntimeError("请保留断言")
    P = example(d)
    n = len(P)
    assert n == comb(d + 3, d) + 1
    T, H = zip(*P)
    I = range(n)
    K = range(d)
    for t, h in P:
        assert len(t) == len(h) == d and 1 <= t[0] <= t[-1] <= 5
        for r in range(d - 1):
            assert t[r] < t[r + 1] or t[r] == t[r + 1] and h[r] <= h[r + 1]
    c = {}
    for i, j in combinations(I, 2):
        c[i, j] = next(
            r
            for r in K
            if T[i][r] < T[j][r] and (T[i][r] + 1 < T[j][r] or H[i][r] <= H[j][r])
        )
    count = 0
    for i, j in product(I, repeat=2):
        if (
            T[i][-1] == 5
            and T[j][0] == 1
            and all(T[i][r] <= T[j][r + 1] + 1 for r in range(d - 1))
        ):
            count += 1
            assert H[i][-1] < H[j][0]
    L = [[1] * d for i in I]
    for j in I:
        for i in range(j):
            r = c[i, j]
            for u in range(r, d):
                L[j][u] = max(L[j][u], L[i][r] + 1)
    assert tuple(tuple(v) for v in L) == T
    D = {}
    for i, j in reversed(list(c)):
        D[i, j] = 1 + max(
            (D[j, k] for k in range(j + 1, n) if c[j, k] < c[i, j]), default=0
        )
        assert D[i, j] == c[i, j] + 1

    def sign(i, j, k):
        return c[i, j] <= c[j, k]

    def unreal(W):
        u, v, w, x = [sign(*s) for s in combinations(W, 3)]
        return (u != v) + (v != w) + (w != x) > 1

    bad = next(W for W in combinations(I, 4) if unreal(W))
    print(
        "d",
        d,
        "点数",
        n,
        "有序边数",
        len(c),
        "返回弧",
        count,
        "精确链长检查通过。违反四点条件的点号",
        bad,
    )


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("d", nargs="*", type=int, default=[5, 6, 7, 8])
    for d in p.parse_args().d:
        check(d)
