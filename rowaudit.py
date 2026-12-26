"""独立穷举所有点数不超过 7 的有序符号表，检验最短路构造与固定见证。"""

from itertools import combinations, product
from functools import lru_cache
from collections import defaultdict
from extend_rows import Table, Graph


@lru_cache(None)
def allsigns(n):
    if n <= 2:
        return [Table(n, "")]
    idx = list(combinations(range(n), 3))
    P = []
    for A in allsigns(n - 1):
        F = A.z.copy()
        E = list(combinations(range(n - 1), 2))

        def go(k):
            if k == len(E):
                P.append(Table(n, "".join("+" if F[u] > 0 else "-" for u in idx)))
                return
            b, c = E[k]
            for s in (-1, 1):
                for a in range(b):
                    t, u, v = F[a, b, c], F[a, b, n - 1], F[a, c, n - 1]
                    if (t != u) + (u != v) + (v != s) > 1:
                        break
                else:
                    F[b, c, n - 1] = s
                    go(k + 1)

        go(0)
    return P


@lru_cache(None)
def masks(n):
    return tuple(
        (
            r,
            [
                (
                    v,
                    tuple(combinations(v, 3)),
                    tuple(tuple(combinations(y, 3)) for y in combinations(v, 4)),
                )
                for v in combinations(range(n), r)
            ],
        )
        for r in range(3, n + 1)
    )


def stats(P):
    K = min(P.n, 2)
    p = q = K - 1
    for r, V in masks(P.n):
        for v, L, Q in V:
            if r - 1 > p and all(P.z[t] > 0 for t in L):
                p = r - 1
            if r - 1 > q and all(P.z[t] < 0 for t in L):
                q = r - 1
            if r > K and all(P.z[w] == P.z[x] and P.z[y] == P.z[z] for w, x, y, z in Q):
                K = r
    return K, p, q


def fit(bound, H):
    return all(a <= b for a, b in zip(bound, H))


def test(N=7):
    queries = rigid = 0
    for n in range(2, N + 1):
        X = allsigns(n)
        A = defaultdict(list)
        for P in X:
            H = stats(P)
            for a in range(1, n):
                if not all(
                    P.z[i, j, k] < 0
                    for i, j in combinations(range(a), 2)
                    for k in range(a, n)
                ):
                    continue
                u = "".join("+" if P.z[v] > 0 else "-" for v in P.triple if v[-1] < a)
                v = "".join("+" if P.z[t] > 0 else "-" for t in P.triple if t[0] >= a)
                A[a, u, v].append((H, P))
        for a in range(1, n):
            for B in allsigns(n - a):
                b = stats(B)
                for k in range(2, N + 1):
                    for p, q in product(range(1, k), repeat=2):
                        H = (k, p, q)
                        if not fit(b, H):
                            continue
                        G = Graph(B, *H)
                        for C in allsigns(a):
                            good = [P for h, P in A[a, C.word, B.word] if fit(h, H)]
                            sol = G.fixed(C)
                            queries += 1
                            assert bool(good) == (sol is not None), (
                                n,
                                a,
                                B.word,
                                C.word,
                                H,
                                sol,
                                good,
                            )
                            if sol is not None:
                                assert any(P.word == sol.word for P in good)
                            for mode, c in [("cup", "+"), ("cap", "-")]:
                                if any(z != c for z in C.word):
                                    continue
                                t, R = G.shortest(mode)
                                assert (t >= a) == bool(good)
                                if R:
                                    assert fit(stats(R), H) if R.n <= N else R.ok(*H)
                            if a == 1 and p == q == k - 1 and G.path()[0] == 1:
                                C1, C2 = G.common()
                                assert len(C1) + len(C2) == k and C1[-1] == C2[-1]
                                for P in good:
                                    for W, f in [(C1, 1), (C2, -1)]:
                                        assert all(
                                            P.z[t] == f
                                            for t in combinations(
                                                (0,) + tuple(i + 1 for i in W), 3
                                            )
                                        )
                                rigid += 1
        print(
            "点数",
            n,
            "符号表",
            len(X),
            "累计检验",
            queries,
            "固定见证",
            rigid,
            flush=True,
        )
    return queries, rigid


if __name__ == "__main__":
    test()
