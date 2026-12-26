from mixed import build, unpack
from itertools import combinations, product
from collections import defaultdict
from rowaudit import fit, stats, allsigns


def test(N=6):
    counts = 0
    for n in range(2, N + 1):
        D = defaultdict(list)
        for P in allsigns(n):
            h = stats(P)
            for m in range(1, n):
                A, B, X = unpack(P, m)
                D[m, A.word, B.word, tuple(X.values())].append((h, P.word))
        for m in range(1, n):
            E = [(i, j, x) for i, j in combinations(range(m), 2) for x in range(n - m)]
            for A in allsigns(m):
                for B in allsigns(n - m):
                    for bits in product([-1, 1], repeat=len(E)):
                        X = dict(zip(E, bits))
                        R = D.get((m, A.word, B.word, bits), [])
                        params = [(k, k - 1, k - 1) for k in range(2, n + 1)]
                        if n <= 5 or R:
                            params.extend(
                                (k, p, q)
                                for k in range(3, n + 1)
                                for p, q in product(range(1, k), repeat=2)
                                if min(p, q) < k - 1
                            )
                        for H in params:
                            good = [w for h, w in R if fit(h, H)]
                            sol = build(A, B, X, *H)
                            counts += 1
                            assert bool(good) == bool(sol), (n, m, A.word, B.word, X, H)
                            if sol:
                                L, U = sol
                                assert L.word in good and U.word in good
                                assert all(
                                    all(
                                        a >= b >= c
                                        for a, b, c in zip(L.word, w, U.word)
                                    )
                                    for w in good
                                )
        print("点数", n, "累计检验", counts, flush=True)
    return counts


if __name__ == "__main__":
    test()
