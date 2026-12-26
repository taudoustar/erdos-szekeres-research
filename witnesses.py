"""计算覆盖所有单点补法的最少见证数，以及对偶的一列互不共用见证的补法。
最少数为 inf 时，返回一个没有任何同侧紧链对的补法。使用默认 K−1 杯帽限制。
"""

from collections import defaultdict
from itertools import count
from heapq import heappush, heappop
from math import inf
from extend_rows import T, S, Graph


def chain(B, j, c, e):
    if e in (S, T):
        return (j,)
    L = B.profile()[0][c]
    a, b = e
    W = [a, b]
    while b != j:
        y = next(
            y
            for y in range(b + 1, B.n)
            if B.z[a, b, y] == c and L[b, y].get(j, 0) == L[a, b][j] - 1
        )
        W.append(y)
        a, b = b, y
    return tuple(W)


def cover(H):
    """H 可为 Graph（左端补点），或 Gap（中间补点）。
    每对链均按该侧的局部点号记录。补法用 (方向,局部点对) 的真变量集表示。
    """
    if H.p != H.K - 1 or H.q != H.K - 1:
        raise ValueError("只适用于无额外杯帽限制的情形")
    edge = defaultdict(dict)

    def push(x, y, w):
        if w <= 1 and w < edge[x].get(y, inf):
            edge[x][y] = w

    if isinstance(H, Graph):
        side = {1: H.B}
        groups = {1: H.arcs}
    else:
        side = H.side
        groups = H.arcs
        for x, y in H.land:
            push(x, y, 0)
    for d, arcs in groups.items():

        def loc(z):
            return z if z in (S, T) else (d, z)

        for a, F in arcs.items():
            for b, w in F.items():
                push(loc(a), loc(b), w)
    dis = {S: 0}
    prev = {}
    seq = count()
    q = [(0, next(seq), S)]
    while q:
        i, _, u = heappop(q)
        if dis[u] != i:
            continue
        for v, w in edge[u].items():
            if i + w < dis.get(v, inf):
                dis[v] = i + w
                prev[v] = u
                heappush(q, (i + w, next(seq), v))

    def placement(i):
        return frozenset(
            (d, e) for d in side for e in side[d].pair if dis.get((d, e), inf) <= i
        )

    if T not in dis:
        return inf, None, [placement(len(dis))]
    k = dis[T]
    path = [T]
    while path[-1] != S:
        path.append(prev[path[-1]])
    V = path[::-1]
    covering = []
    for l, (a, b) in enumerate(zip(V, V[1:])):
        if edge[a][b] == 0:
            continue
        d, (_, j, u) = a
        dd, (_, jj, v) = b
        assert d == dd and j == jj and u + v == H.K

        def key(x):
            return x if x in (S, T) else x[1]

        g = chain(side[d], j, 1, key(V[l - 1]))
        h = chain(side[d], j, -1, key(V[l + 2]))
        assert len(g) == u and len(h) == v
        covering.append((d, g, h))
    assert len(covering) == k
    return k, covering, [placement(i) for i in range(k)]
