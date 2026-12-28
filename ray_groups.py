"""Exact checks for 射线分组与奇数子集.md. Python 3.10+, standard library."""
from collections import Counter
from functools import cmp_to_key
from fractions import Fraction
from itertools import combinations, product
from math import comb
from random import Random

from convex_check import hull, lower_example, max_convex, turn
from cyclic_labels import constraints, encode, lengths


def changes(word):
    """One half of the changes on the circle formed by w and its complement."""
    return sum(a != b for a, b in zip(word, word[1:])) + int(word[0] == word[-1])


def ray_groups(points, p):
    # Count the positive runs on the full direction circle, independently
    # of the subsequent slope sweeps.
    rays = [(s * (x - p[0]), s * (y - p[1]), s)
            for x, y in points if (x, y) != p for s in (1, -1)]

    def half(u):
        return int(u[1] < 0 or (u[1] == 0 and u[0] < 0))

    def compare(u, v):
        return half(u) - half(v) or u[1] * v[0] - u[0] * v[1]

    rays.sort(key=cmp_to_key(compare))
    adj = list(zip(rays, rays[1:] + rays[:1]))
    if any(u[0]*v[1] == u[1]*v[0] for u, v in adj):
        raise ValueError("Collinear triple")
    return sum(u[2] > v[2] for u, v in adj)


def project(points, o):
    """Integer linear map taking a supporting half-plane to x>0, then (y/x,1/x)."""
    H = hull(points)
    i = H.index(o)
    a, b = H[i - 1], H[(i + 1) % len(H)]
    nx, ny = a[1] - b[1], b[0] - a[0]
    pairs = []
    for p in points:
        if p != o:
            dx, dy = p[0] - o[0], p[1] - o[1]
            x, y = nx * dx + ny * dy, nx * dy - ny * dx
            assert x == turn(a, o, p) + turn(o, b, p) and x > 0
            pairs.append(((Fraction(y, x), Fraction(1, x)), p))
    pairs.sort()
    return [q for q, p in pairs], [p for q, p in pairs]


def projected_paths(points, o, k, groups):
    Q, original = project(points, o)
    n = len(Q)
    events = sorted(((Q[j][1]-Q[i][1])/(Q[j][0]-Q[i][0]), i, j)
                    for i, j in combinations(range(n), 2))
    f, g = [0] * n, [0] * n
    words = [''] * n
    paths = [''] * n
    for _, i, j in events:
        words[j] += 'L'
        words[i] += 'R'
        df = max(0, f[i]+1-f[j])
        dg = max(0, g[j]+1-g[i])
        if df:
            assert g[j] <= k-2
        paths[j] += 'L'*df
        paths[i] += 'R'*dg
        f[j] += df
        g[i] += dg
        assert f[j] > f[i] and g[i] > g[j]
    codes = set()
    for i, p in enumerate(original):
        assert 2*words[i].count("RL")+1 == groups[p]
        assert f[i] <= k-2 and g[i] <= k-1
        w = paths[i] + "R"*(k-1-g[i])
        corners = tuple((w[:h].count("L"), w[:h].count("R"))
                        for h in range(1, len(w)) if w[h-1:h+1] == "RL")
        assert len(corners) <= (groups[p]-1)//2
        assert all(0 <= x < f[i] and 1 <= y <= k-2 for x, y in corners)
        codes.add((f[i], corners))
    assert len(codes) == n
    return Q


def three_groups(Q, k):
    """Check rectangle signs and the shared-endpoint count after projection."""
    n = len(Q)
    I = [set() for _ in Q]
    J = [set() for _ in Q]
    triples = list(combinations(range(n), 3))
    for i, p, j in triples:
        if turn(Q[i], Q[p], Q[j]) < 0:
            I[p].add(i)
            J[p].add(j)
    for i, p, j in triples:
        assert (i in I[p] and j in J[p]) == (turn(Q[i], Q[p], Q[j]) < 0)

    a, b = [1]*n, [1]*n
    for p in range(n):
        for i in range(p):
            length = 1 + (a[i] if p in J[i] else b[i])
            b[p] = max(b[p], length)
            if i not in I[p]:
                a[p] = max(a[p], length)
    assert max(b) <= k-1
    for rank in set(a):
        x, *Y = [p for p in range(n) if a[p] == rank]
        u, v = {}, {}
        for p in Y:
            assert {x, *u} <= I[p] and J[p]
            u[p] = 1 + max((u[i] for i in u if p not in J[i]), default=0)
            v[p] = 1 + max((v[i] for i in v if p in J[i]), default=0)
            assert rank + u[p] <= k-1 and v[p] <= k-2 and u[p]+v[p] <= k
        assert len(set(zip(u.values(), v.values()))) == len(Y)
    assert n+1 <= 2 + 2*comb(k, 3)


def tight_codes(points, k, groups):
    # Positive affine shear makes all horizontal coordinates distinct.
    span = max(y for x, y in points) - min(y for x, y in points) + 1
    order = sorted(points)
    P = [(x*span+y, y) for x, y in order]
    U, D, events = lengths(P)
    n = len(P)
    edges = list(constraints(U, D, k, [0]*n, [0]*n))
    d = [0] + [None]*(2*n-1)
    for _ in range(2*n):
        changed = False
        for i, j, w in edges:
            if d[i] is not None and (d[j] is None or d[j] < d[i]+w):
                d[j] = d[i]+w
                changed = True
        if not changed:
            break
    else:
        return None
    assert set(j for i, j, w in edges if d[i]+w == d[j]) >= set(range(1, 2*n))
    codes = encode(d[:n], d[n:], k, events)
    assert all(changes(code) <= groups[p] for code, p in zip(codes, order))
    return codes


def check(P, all_anchors=False):
    k = len(max_convex(P))
    H = hull(P)
    G = {p: ray_groups(P, p) for p in P}
    assert set(H) == {p for p in P if G[p] == 1}
    assert all(d % 2 for d in G.values())
    T = [p for p in P if G[p] <= 3]
    for o in H if all_anchors else H[:1]:
        Q = projected_paths(P, o, k, G)
        three_groups(Q if len(T) == len(P) else project(T, o)[0], k)
    codes = tight_codes(P, k, G)
    for t in range(1 + max(G.values())//2):
        m = sum(d <= 2*t+1 for d in G.values())
        assert m <= 1 + sum(comb(k-1, j+1)*comb(k-2, j) for j in range(t+1))
        if codes is not None:
            assert m <= sum(comb(k, 2*j+1) for j in range(t+1))
    return k, G, codes


def main():
    for k in range(1, 15):
        counts = Counter(changes(w) for w in product((0, 1), repeat=k) if sum(w)%2 == 0)
        assert counts == Counter({d: comb(k, d) for d in range(1, k+1, 2)})
    for k in range(3, 9):
        P = lower_example(k+1)
        size, G, words = check(P, all_anchors=k <= 6)
        assert size == k and words is not None
        assert Counter(G.values()) == Counter({d: comb(k, d) for d in range(1, k+1, 2)})
        assert Counter(map(changes, words)) == Counter(G.values())
        for x, y in P:
            mask = x % (4*k*4**(k-1))
            digits = [(mask // 4**i) % 4 for i in range(k-1)]
            assert G[x, y] == 1+2*sum(a > b for a, b in zip(digits, digits[1:]))
        print(f"k={k}  d:count = {dict(sorted(Counter(G.values()).items()))}")

    obstruction = list(enumerate([4, 4, 3, 3, 5, 1]))
    k, _, words = check(obstruction, True)
    assert k == 4 and words is None
    rng = Random(263577)
    success = 0
    for trial in range(400):
        P = []
        while len(P) < 5+trial%13:
            q = rng.randrange(90), rng.randrange(90)
            if q not in P and all(turn(a, b, q) for a, b in combinations(P, 2)):
                P.append(q)
        success += check(P, trial < 80)[2] is not None
    print(f"400 random sets passed, of which {success} admit tight labels.")


if __name__ == "__main__":
    main()
