"""穷举固定间隙检验。先在整体上生成答案，再与图的判定及两个极端补法比较。"""

from middle import Gap, extract, Table
from itertools import combinations
from collections import defaultdict
from gapdist import Dist
from rowaudit import stats, allsigns, fit
from itertools import product


def admissible(P, i, j):
    L = range(i)
    C = range(i, j)
    R = range(j, P.n)
    for a, b in combinations(C, 2):
        if any(P.z[x, a, b] < 0 for x in L) or any(P.z[a, b, x] > 0 for x in R):
            return False
        if any(P.z[x, a, y] != P.z[x, b, y] for x in L for y in R):
            return False
    return True


def test(N=6):
    cases = 0
    for n in range(3, N + 1):
        X = allsigns(n)
        D = defaultdict(list)
        for P in X:
            h = stats(P)
            for i, j in combinations(range(1, n), 2):
                if not admissible(P, i, j):
                    continue
                Q, C = extract(P, i, j - i)
                w = "".join(
                    "+" if P.z[z] > 0 else "-"
                    for z in P.triple
                    if z[0] >= i and z[2] < j
                )
                D[i, j, Q.word, w, tuple(C.values())].append((h, P.word))
        for i, j in combinations(range(1, n), 2):
            e = [(x, y) for x in range(i) for y in range(i, n - j + i)]
            for Q in allsigns(n - j + i):
                h = stats(Q)
                for bits in product([-1, 1], repeat=len(e)):
                    U = dict(zip(e, bits))
                    for A in allsigns(j - i):
                        g = D[i, j, Q.word, A.word, bits]
                        for K in range(2, n + 1):
                            for p, q in product(range(1, K), repeat=2):
                                H = K, p, q
                                if not fit(h, H):
                                    continue
                                if not g and (p < K - 1 or q < K - 1):
                                    continue
                                Y = Gap(Q, i, U, *H)
                                R = Y.build(A)
                                cases += 1
                                W = Dist(Y)
                                assert W.test(A) == bool(R)
                                for mode, c in [("cup", "+"), ("cap", "-")]:
                                    if all(t == c for t in A.word):
                                        assert (W.length(mode)[0] >= A.n) == bool(R)
                                good = [t for b, t in g if fit(b, H)]
                                assert bool(good) == bool(R), (
                                    n,
                                    i,
                                    j,
                                    U,
                                    Q.word,
                                    A.word,
                                    H,
                                )
                                if R:
                                    r, s = R
                                    assert r.word in good and s.word in good
                                    for x, y, z in r.triple:
                                        if i <= z < j and y < i:
                                            assert r.z[x, y, z] >= s.z[x, y, z]
                                        else:
                                            assert r.z[x, y, z] <= s.z[x, y, z]
        print("总点数", n, "累计检验", cases, flush=True)
    return cases


if __name__ == "__main__":
    test()
