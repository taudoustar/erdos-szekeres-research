"""有序符号的五点重排与 K≤4 时的穷举检验。Python 3.9 或以上。
K=5 的 17 点检查单独使用 half6-proof.zip。
"""

from itertools import product, combinations, permutations


def quad(f):
    return sum(x != y for x, y in zip(f, f[1:])) <= 1


def project():
    """从最前一点按有向角重排其余四点。"""
    V = range(5)
    T = list(combinations(V, 3))
    n = 0
    for A in product([1, -1], repeat=10):
        t = dict(zip(T, A))

        def s(*b):
            return t[tuple(sorted(b))] * (-1) ** sum(
                i > j for i, j in combinations(b, 2)
            )

        if not all(
            quad([s(*u) for u in combinations(U, 3)]) for U in combinations(V, 4)
        ):
            continue
        order = [
            O
            for O in permutations(range(1, 5))
            if all(s(0, i, j) < 0 for i, j in combinations(O, 2))
        ]
        assert len(order) == 1
        f = [s(*u) for u in combinations(order[0], 3)]
        assert quad(f)
        n += 1
    assert n == 62
    return n


def small(K):
    """枚举删去最前一点并重排后的符号，排除 K 点帽、凸 K+1 边形。"""
    n = 2 ** (K - 1)
    sign = {}

    def convex(U):
        for a, b, c, d in combinations(U, 4):
            if sign[a, b, c] != sign[a, b, d] or sign[a, c, d] != sign[b, c, d]:
                return False
        return True

    count = [0] * (n + 1)

    def rec(m):
        count[m] += 1
        if m == n:
            return
        cols = list(combinations(range(m), 2))

        def grow(h):
            if h == len(cols):
                if any(
                    all(sign[t] < 0 for t in combinations(U + (m,), 3))
                    for U in combinations(range(m), K - 1)
                ):
                    return
                if any(convex(U + (m,)) for U in combinations(range(m), K)):
                    return
                rec(m + 1)
                return
            b, c = cols[h]
            for z in (-1, 1):
                if all(
                    quad([sign[a, b, c], sign[a, b, m], sign[a, c, m], z])
                    for a in range(b)
                ):
                    sign[b, c, m] = z
                    grow(h + 1)

        grow(0)

    rec(0)
    assert not count[-1]
    return count


if __name__ == "__main__":
    print("重排通过的五元符号表数", project())
    for K in (2, 3, 4):
        print("K =", K, "各层的剩余数", small(K))
