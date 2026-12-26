"""每个 K≥4 的实坐标例子。固定中间的跨侧转向时最多补一个点，没有通用的 K−1 个旧点作见证。
用法为 python twosides.py 4 5 6 7。可加 --save 输出最后一次的两种补法。
"""

from realrows import table
from middle import Gap
from gapdist import Dist
from witnesses import cover
from itertools import combinations
from argparse import ArgumentParser
from csv import writer


def sample(K, r=None):
    if K < 4:
        raise ValueError("K 至少为 4")
    if r is None:
        r = K // 2
    if not 2 <= r <= K - 2:
        raise ValueError("r 不合要求")
    # 一段杯接一段帽，两段之间为正。右侧取另一个这样的例子的镜像。
    M = 100 * K**6

    def arm(j):
        T = [(u, u * u) for u in range(K - 3)] + [
            (K - 3 + v, (K - 3) ** 2 + 16 * K**3 * v - v * v) for v in range(j)
        ]
        return [(u - M, M * u + v) for u, v in T]

    L = arm(r)
    R = [(-x, y) for x, y in reversed(arm(K - r))]
    a = (-M + 2 * K, M * (2 * K + 1))
    b = (-a[0], a[1])
    return L, R, a, b


def check(K, r=None):
    L, R, a, b = sample(K, r)
    m = len(L)
    B = table(L + R)
    assert B.bounds()[0] == K
    X = {(i, j): -1 for i in range(m) for j in range(m, B.n)}
    G = Gap(B, m, X, K)
    W = Dist(G)
    assert W.length("cup")[0] == W.length("cap")[0] == 1
    k, pairs, packing = cover(G)
    assert k == 2
    for e, c in [(a, 1), (b, -1)]:
        P = table(L + [e] + R)
        assert P.bounds()[0] == K
        assert all(P.z[i, m, j + 1] == -1 for i, j in X)
        assert all(P.z[i, j, m] == c for i, j in combinations(range(m), 2))
        assert all(
            P.z[m, i + 1, j + 1] == -c for i, j in combinations(range(m, B.n), 2)
        )
    return L, R, a, b, pairs


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("K", type=int, nargs="*", default=[4, 5, 6, 7])
    parser.add_argument("--save")
    opt = parser.parse_args()
    for K in opt.K:
        L, R, a, b, C = check(K)
        print("K", K, "旧点数", len(L) + len(R), "最少见证链对", len(C), C)
    if opt.save:
        with open(opt.save, "w", newline="", encoding="utf-8") as f:
            w = writer(f)
            w.writerow(["part", "x", "y"])
            for label, part in [("L", L), ("a", [a]), ("b", [b]), ("R", R)]:
                for x, y in part:
                    w.writerow([label, x, y])


if __name__ == "__main__":
    main()
