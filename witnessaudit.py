"""核对见证覆盖和对偶的补法。先用符号表穷举所有可能的单点补法，独立列出所有同侧凸 K 点集。"""

from rowaudit import stats, allsigns
from extend_rows import Graph, Table
from middle import extract, Gap
from witnesses import cover
from itertools import combinations
from math import inf
from collections import defaultdict, Counter


def data(P, i):
    true = set()
    W = defaultdict(set)
    for d in (1, -1):
        V = range(i + 1, P.n) if d == 1 else range(i - 1, -1, -1)

        def color(a, b):
            return d * P.z[tuple(sorted([i, V[a], V[b]]))]

        true.update(
            (d, (a, b)) for a, b in combinations(range(len(V)), 2) if color(a, b) > 0
        )
        for j in range(len(V)):
            for t in range(j + 1):
                for X in combinations(range(j), t):
                    cells = sorted([i, V[j]] + [V[h] for h in X])

                    def good(Z):
                        a, b, c, d = [P.z[s] for s in combinations(Z, 3)]
                        return a == b and c == d

                    if not all(good(Z) for Z in combinations(cells, 4)):
                        continue
                    U = tuple(h for h in X if color(h, j) > 0) + (j,)
                    D = tuple(h for h in X if color(h, j) < 0) + (j,)
                    W[t + 2].add((d, U, D))
    return frozenset(true), W


def check(G, D):
    k, H, P = cover(G)
    if k == inf:
        assert P[0] in D and not D[P[0]]
    else:
        assert len(H) == len(P) == k
        for Z in D.values():
            assert Z.intersection(H)
        seen = set()
        for w, c in zip(P, H):
            assert w in D and c in D[w] and not D[w].intersection(seen)
            seen.update(D[w])
    return k


def run(N=7):
    counts = Counter()
    for n in range(2, N + 1):
        D = defaultdict(list)
        for P in allsigns(n):
            bound = stats(P)[0]
            for i in range(n - 1):
                if i:
                    Q, X = extract(P, i)
                else:
                    Q = Table(
                        n - 1,
                        "".join(
                            "+" if P.z[w] > 0 else "-" for w in P.triple if w[0] > 0
                        ),
                    )
                    X = {}
                true, W = data(P, i)
                D[i, Q.word, tuple(X.items())].append((bound, true, W))
        for (i, w, X), L in D.items():
            Q = Table(n - 1, w)
            for K in range(max(2, stats(Q)[0]), n + 1):
                G = Gap(Q, i, dict(X), K) if i else Graph(Q, K)
                H = {t: W[K] for b, t, W in L if b <= K}
                v = check(G, H)
                counts[bool(i), v] += 1
        print(n, sum(counts.values()), counts, flush=True)


if __name__ == "__main__":
    run()
