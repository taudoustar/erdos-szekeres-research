"""检查两张 36 点三阶 signotope。用同目录的 extend_rows.py 与 order36.txt。"""

from itertools import combinations, product
from collections import Counter
from pathlib import Path
from extend_rows import Table


def label(A):
    I = {}
    W = {}
    # I 按边数计最长杯（固定末边），W 按边数计最长帽（固定首边）
    for i, j in A.pair:
        I[i, j] = 1 + max((I[k, i] for k in range(i) if A.z[k, i, j] > 0), default=0)
    for i, j in reversed(A.pair):
        W[i, j] = 1 + max(
            (W[j, k] for k in range(j + 1, A.n) if A.z[i, j, k] < 0), default=0
        )
    X = [[1] * 3 for i in A.V]
    Y = [[1] * 3 for i in A.V]
    for i, j in A.pair:
        r = W[i, j] - 1
        for s in range(r, 3):
            X[j][s] = max(X[j][s], I[i, j] + 1)
            Y[j][s] = max(Y[j][s], Y[i][r] + 1)
    return W, X, Y


def heights(T, W, wide):
    n = len(T)
    assert len({tuple(s) for s in T}) == n
    assert all(1 <= a <= b <= c <= 6 for a, b, c in T)
    E = []
    for i, t in enumerate(T):
        for r in (0, 1):
            if t[r] == t[r + 1]:
                E.append(((i, r), (i, r + 1), 0))
    for (i, j), k in W.items():
        r = k - 1
        assert T[i][r] < T[j][r]
        if T[i][r] + 1 == T[j][r] and (
            wide or max(abs(a - b) for a, b in zip(T[i], T[j])) <= 1
        ):
            E.append(((i, r), (j, r), 0))
    back = 0
    for i, j in product(range(n), repeat=2):
        if (
            T[i][2] == 6
            and T[j][0] == 1
            and T[i][0] <= T[j][1] + 1
            and T[i][1] <= T[j][2] + 1
        ):
            E.append(((i, 2), (j, 0), 1))
            back += 1
    h = {(i, r): 0 for i in range(n) for r in range(3)}
    for _ in range(len(h)):
        change = False
        for x, y, v in E:
            if h[y] < h[x] + v:
                h[y] = h[x] + v
                change = True
        if not change:
            break
    assert all(h[y] >= h[x] + v for x, y, v in E)
    return len(E), back, max(h.values())


def obstruction(A, P):
    # 每行表示 |[iac][ibd]|>|[iad][ibc]|。最后各因子指数差同时为 0。
    C = Counter()

    def s(i, j, k):
        return A.z[tuple(sorted((i, j, k)))] * (
            1 if (i - j) * (j - k) * (k - i) > 0 else -1
        )

    for v in [
        (1, 9, 23, 12, 34),
        (9, 1, 0, 34, 12),
        (10, 23, 34, 5, 9),
        (12, 23, 0, 9, 18),
        (18, 0, 23, 34, 12),
        (23, 12, 10, 5, 9),
        (23, 5, 1, 34, 12),
        (34, 10, 0, 18, 9),
        (34, 18, 5, 23, 10),
    ]:
        i, a, b, c, d = [P[x] for x in v]
        assert (
            s(i, a, b) * s(i, c, d)
            == s(i, a, d) * s(i, b, c)
            == s(i, a, c) * s(i, b, d)
        )
        for x, y, u in [(a, c, 1), (b, d, 1), (a, d, -1), (b, c, -1)]:
            C[tuple(sorted((i, x, y)))] += u
    assert all(v == 0 for v in C.values())
    return len(C)


def main():
    if not __debug__:
        raise RuntimeError("请勿关闭断言")
    t = (
        Path(__file__)
        .with_name("order36.txt")
        .read_text(encoding="ascii")
        .strip()
        .split("\n\n")
    )
    assert len(t) == 2
    for j, word in enumerate(t):
        A = Table(36, "".join(word.split()))
        assert A.valid() and A.bounds() == (8, 5, 3)
        W, X, Y = label(A)
        if j == 0:
            assert X == Y
        s = heights(X, W, j == 1)
        U = [0, 1, 5, 9, 10, 12, 18, 23, 34]
        V = [33, 0, 1, 29, 25, 12, 4, 6, 22]
        u = obstruction(A, dict(zip(U, U if j == 0 else V)))
        print(
            "表",
            j + 1,
            "最大凸集、杯边数、帽边数",
            A.bounds(),
            "两套坐标相异点数",
            sum(x != y for x, y in zip(X, Y)),
        )
        print("总弧数、返回弧数、最大高度", s, "行列式因子种数", u)


if __name__ == "__main__":
    main()
