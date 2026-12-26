"""随机整数点测试。穷举小规模高度单元的全部多重组合，独立判定杯段与帽段最大长度。"""

from realrows import Strip, table, turn
from extend_rows import Table
from itertools import combinations, combinations_with_replacement
from random import Random
from fractions import Fraction


def test(N=5, samples=25):
    rng = Random(18241)
    count = cases = 0
    for n in range(1, N + 1):
        for _ in range(samples):
            while True:
                B = list(enumerate(rng.sample(range(-5 * n, 5 * n + 1), n)))
                try:
                    Q = table(B)
                    break
                except ValueError:
                    pass
            K = max(Q.bounds()[0], 2) + rng.randrange(2)
            c = Fraction(-rng.randrange(1, 4), rng.randrange(1, 4))
            G = Strip(B, c, K)
            allowed = G.intervals()[0]
            Y = [(c, G.sample(i)[0]) for i in range(len(G.H) + 1)]
            I = [i for i, p in enumerate(Y) if table([p] + B).bounds()[0] <= K]
            assert I == allowed
            a, b = G.check()
            for h, s in ((a, 1), (b, -1)):
                cases += 1

                def valid(cells):
                    r = len(cells)

                    def sign(i, j, k):
                        if k < r:
                            return s
                        if j < r:
                            return -1
                        if i < r:
                            return turn(Y[cells[i]], B[j - r], B[k - r])
                        return Q.z[i - r, j - r, k - r]

                    w = "".join(
                        "+" if sign(*z) > 0 else "-"
                        for z in combinations(range(r + n), 3)
                    )
                    T = Table(r + n, w)
                    assert T.valid()
                    return T.bounds()[0] <= K

                # 删除任意点仍合法，只需穷举计算值及其下一长度。
                for r in range(max(1, h), h + 2):
                    ok = False
                    for v in combinations_with_replacement(I, r):
                        count += 1
                        if valid(v):
                            ok = True
                            break
                    assert ok == (r == h)
        print("旧点数", n, "累计上限检验", cases, "累计候选表", count, flush=True)


if __name__ == "__main__":
    test()
