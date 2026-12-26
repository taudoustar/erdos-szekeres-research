"""验证八个内点的双点扩充引理。Python 3.9+ 标准库，不依赖求解器。"""

from itertools import combinations, permutations
from collections import Counter, defaultdict


def good(a, b, c, d):
    return (a != b) + (b != c) + (c != d) <= 1


def candidates():
    # 用 0 表示内层的一个凸包顶点。从它逆时针看 1,...,7。
    Z = {}

    def search(n):
        if n == 8:
            yield {**Z, **{(0, i, j): 1 for i, j in combinations(range(1, 8), 2)}}
            return
        E = list(combinations(range(1, n), 2))

        def put(t):
            if t == len(E):
                for u in combinations(range(1, n), 3):
                    if all(Z[x] > 0 for x in combinations(u + (n,), 3)):
                        return
                for u in combinations(range(1, n), 4):
                    if all(convex(q, Z) for q in combinations(u + (n,), 4)):
                        return
                yield from search(n + 1)
                return
            i, j = E[t]
            for s in (-1, 1):
                if all(
                    good(Z[k, i, j], Z[k, i, n], Z[k, j, n], s) for k in range(1, i)
                ):
                    Z[i, j, n] = s
                    yield from put(t + 1)
                    del Z[i, j, n]

        yield from put(0)

    yield from search(3)


def convex(v, Z):
    a, b, c, d = (Z[x] for x in combinations(v, 3))
    return a == b and c == d


def oriented(A):
    Z = {}
    for (i, j, k), v in A.items():
        for u in ((i, j, k), (j, k, i), (k, i, j)):
            Z[u] = v
            Z[u[::-1]] = -v
    return Z


V = tuple(range(8))
triples = list(combinations(V, 3))
pairs = list(permutations(V, 2))


def name(A):
    # 用从其他内层凸包顶点看到的次序作重标号，同时允许整体镜像。
    Z = oriented(A)
    words = []
    for i in V:
        B = [j for j in V if j != i]
        rank = {j: sum(Z[i, k, j] > 0 for k in B if j != k) for j in B}
        if sorted(rank.values()) != list(range(7)):
            continue
        Q = tuple(sorted(B, key=rank.get))
        for t, s in [(Q, 1), (Q[::-1], -1)]:
            words.append(tuple(s * Z[x] for x in combinations((i,) + t, 3)))
    return min(words)


def observers(Z):
    # 先检查从外部顶点看时，候选角度序是否满足所有四点条件。
    OK = {t for t in permutations(V, 4) if good(*(Z[x] for x in combinations(t, 3)))}
    Q = list(permutations(range(3)))
    for n in range(3, 8):
        R = []
        for q in Q:
            for i in range(n + 1):
                p = q[:i] + (n,) + q[i:]
                if all(x in OK for x in combinations(p, 4) if n in x):
                    R.append(p)
        Q = R
    M = {}
    for q in Q:
        T = {t for t in combinations(q, 4) if all(Z[x] > 0 for x in combinations(t, 3))}
        if T:
            M[q] = T
    return M


def adjacent(q, r, Z):
    # q 的观察点看到下一外层顶点在所有内点之前。
    for i, j, k in combinations(q, 3):
        a, b, c = r.index(i), r.index(j), r.index(k)
        if not good(a < b, a < c, b < c, Z[i, j, k] > 0):
            return False
    return True


def joint(q, r, Z, sets):
    # 允许两个观察点不相邻。把第二观察点插入 q 的某个间隙。
    common = sets[q] & sets[r]
    if not common:
        return False
    pos = {v: i for i, v in enumerate(r)}
    for t in range(9):
        if set(q[t:]) != set(r[: 8 - t]):
            continue
        if not any(
            tuple(x for x in q[t:] + q[:t] if x in W) == tuple(x for x in r if x in W)
            for W in common
        ):
            continue

        # 三元组里若有新点 -1，就循环移到第一位来读 r 给出的符号。
        def sign(a, b, c):
            if b < 0:
                a, b, c = b, c, a
            if c < 0:
                a, b, c = c, a, b
            if a < 0:
                return pos[b] < pos[c]
            return Z[a, b, c] > 0

        p = q[:t] + (-1,) + q[t:]
        if all(
            good(*(sign(*x) for x in combinations(w, 3)))
            for w in combinations(p, 4)
            if -1 in w
        ):
            return True
    return False


def check(A):
    Z = oriented(A)
    M = observers(Z)
    index = defaultdict(list)
    for q, Ts in M.items():
        for T in Ts:
            index[T].append(q)
    edges = {e for L in index.values() for e in permutations(L, 2)}
    edges = {(q, r) for q, r in edges if adjacent(q, r, Z)}
    events = {p: [] for p in pairs}
    for q, r in edges:
        for i, j in combinations(q, 2):
            if r.index(i) > r.index(j):
                events[i, j].append((q, r))
    if not all(events.values()):
        return 0
    needed = sorted(events.values(), key=len)
    sets = {q: {frozenset(t) for t in T} for q, T in M.items()}
    # 在当前可作外层顶点的次序中，把与 q 不相容的去掉。
    # 若每一类交叉事件都还能在剩余次序间发生，q 才有保留的必要。
    S = set(M)
    for level in [1, 2]:
        near = {q: {q} for q in S}
        for q, r in combinations(sorted(S), 2):
            if not sets[q] & sets[r]:
                continue
            if level == 2 and not joint(q, r, Z, sets):
                continue
            near[q].add(r)
            near[r].add(q)
        while S:

            def test(q):
                K = near[q] & S
                return all(any(a in K and b in K for a, b in E) for E in needed)

            T = {q for q in S if test(q)}
            if S == T:
                break
            S = T
        if not S:
            return level
    raise AssertionError(("仍有观察次序", len(S)))


def main():
    if not __debug__:
        raise RuntimeError("请勿关闭断言")
    data = Counter(name(a) for a in candidates())
    print("候选总数、归类数", sum(data.values()), len(data))
    out = Counter()
    for sig in sorted(data):
        out[check(dict(zip(triples, sig)))] += 1
    print("各轮排除的类数", sorted(out.items()))
    assert sum(out.values()) == len(data) and len(data) > 0
    print("验证通过")


if __name__ == "__main__":
    main()
