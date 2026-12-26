"""由有序转向符号构造两族交换次序。参见《交换步与共端帽》第 8 节。
利用 Python 标准库检验 2 至 7 个点的所有符号表和两个 36 点例子。
"""

from itertools import combinations as choose
from pathlib import Path
from math import comb
from signotope_base import quad


def tables(n):
    sign = {}

    def go(i, pairs):
        if i == n:
            yield sign.copy()
            return
        if not pairs:
            yield from go(i + 1, list(choose(range(i + 1), 2)))
            return
        b, c = pairs[0]
        for z in (-1, 1):
            if all(
                quad((sign[a, b, c], sign[a, b, i], sign[a, c, i], z)) for a in range(b)
            ):
                sign[b, c, i] = z
                yield from go(i, pairs[1:])

    yield from go(0, [])


def arrow(z, n, sign):
    """I 为末边固定时的最大边数，R 是本文的交换步号。"""
    I, R = {}, {}
    for b in range(1, n):
        for a in range(b):
            I[a, b] = 1 + max(
                (I[p, a] for p in range(a) if z[p, a, b] == sign), default=0
            )
            # 所有直接箭头的最大阈值
            R[a, b] = max(I[u, b] for u in range(a + 1) if u == a or z[u, a, b] == sign)
        for a in reversed(range(b)):
            for p in range(a + 1, b):
                R[a, b] = max(R[a, b], min(R[a, p], R[p, b]))
    assert max(I.values()) == max(R.values())
    for a, b, c in choose(range(n), 3):
        assert min(R[a, b], R[b, c]) <= R[a, c] <= max(R[a, b], R[b, c])
        if z[a, b, c] == sign:
            assert R[a, b] < I[b, c]
    return R, I


def ranks(z, n):
    assert n >= 2 and set(z.values()) <= {-1, 1}
    assert all(quad([z[T] for T in choose(V, 3)]) for V in choose(range(n), 4))
    U, I = arrow(z, n, 1)
    V, J = arrow(z, n, -1)
    m, d = max(I.values()) + 1, max(J.values())
    C = {e: d + 1 - v for e, v in V.items()}
    # 核对每一步确实构成全序。位置从 0 起算。
    for col in (C, U):
        for r in range(max(col.values()) + 1):
            before = [0] * n
            for (a, b), s in col.items():
                before[a if s <= r else b] += 1
            assert sorted(before) == list(range(n))
            for (a, b), s in col.items():
                assert (before[b] < before[a]) == (s <= r)
    T = [
        tuple(
            1 + max((U[p, q] for p in range(q) if C[p, q] <= i), default=0)
            for i in range(1, d + 1)
        )
        for q in range(n)
    ]
    assert len(set(T)) == n
    for t in T:
        assert 1 <= t[0] <= t[-1] <= m and sorted(t) == list(t)
    for (a, b), c in C.items():
        assert T[a][c - 1] <= U[a, b] < T[b][c - 1]
    return m, d, T, C, U, sum(R[e] > K[e] for R, K in ((V, J), (U, I)) for e in R)


def matches(T, C, m):
    """直接求所有颜色不降的 m 点链首尾。"""
    n = len(T)
    W = {}
    starts = set()
    ends = set()
    pairs = []
    for q, t in enumerate(T):
        for r, h in enumerate(t):
            V = {q} if h == 1 else set()
            if r > 0 and h == t[r - 1]:
                V |= W[q, r - 1]
            for p in range(q):
                if C[p, q] == r + 1 and T[p][r] + 1 == h:
                    V |= W[p, r]
            W[q, r] = V
        if t[-1] == m:
            for p in W[q, len(t) - 1]:
                assert T[p][0] == 1
                if all(b <= a + 1 for a, b in zip(T[p][1:], t[:-1])):
                    pairs.append((p, q))
                    starts.add(p)
                    ends.add(q)
    return len(pairs), len(starts), len(ends)


def test():
    if not __debug__:
        raise RuntimeError("核对时不能关闭断言")
    for n, count in [(2, 1), (3, 2), (4, 8), (5, 62), (6, 908), (7, 24698)]:
        total = changed = 0
        for z in tables(n):
            m, d, T, C, U, x = ranks(z, n)
            total += 1
            changed += x
            if n > comb(m + d - 2, d):
                assert matches(T, C, m)[0] > 0
        assert total == count
        print(n, "点，表数", total, "严格提高边数的次数", changed)
    for i, word in enumerate(
        Path(__file__)
        .with_name("order36.txt")
        .read_text(encoding="ascii")
        .strip()
        .split("\n\n")
    ):
        word = "".join(word.split())
        assert len(word) == comb(36, 3)
        assert set(word) == {"+", "-"}
        z = {e: 1 if s == "+" else -1 for e, s in zip(choose(range(36), 3), word)}
        m, d, T, C, U, x = ranks(z, 36)
        assert (m, d) == (6, 3)
        print(
            "36 点表",
            i + 1,
            "严格提高次数",
            x,
            "合格首尾对、起点和终点数",
            matches(T, C, m),
        )


if __name__ == "__main__":
    test()
