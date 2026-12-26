"""《相邻首尾》的离散计数检验，仅用标准库。
python adjacent_check.py --all-four
"""

from itertools import combinations_with_replacement, product
from argparse import ArgumentParser
import random
from collections import Counter

STEPS = {
    "R": (1, 0),
    "L": (-1, 0),
    "u": (-1, 1),
    "v": (1, -1),
    "A": (-2, 1),
    "B": (0, -1),
}


def local(b, l, u, d, j, c, p, o, e, f):
    h = p + o + e + f
    assert 0 <= b + l + u <= h <= 1 and 0 <= c <= p
    L = (
        2 * l
        + 2 * (o + e)
        + f * (u + l + d)
        + u * (j + f)
        + d * (o + e)
        + 2 * d
        - d * b
        - j * c
    )
    T = 2 * (l + u) * (1 - p) + 2 * d - (d + j) * (p - l - u)
    assert L - T == 2 * (o + e) * (1 - u) + 2 * u * (h - 1) + l * (
        f + 2 * p - j
    ) + d * (h - b - l - u) + j * (p - c)
    assert L >= T
    return L, T


def local_check():
    n = 0
    for b, l, u, d, j, c, p, o, e, f in product((0, 1), repeat=10):
        if b + l + u > p + o + e + f or p + o + e + f > 1 or c > p:
            continue
        local(b, l, u, d, j, c, p, o, e, f)
        n += 1
    print("local configurations", n)


def pos(z, y, m):
    return (z - 1) % (m + 1), y % m


def tau(p, r, m):
    return (m - p, (r + p) % m)


def grid(m):
    return [(p, r) for p in range(m + 1) for r in range(m)]


def other(q):
    p, r = q
    return (r + 1, p) if p <= r else (r, p - 1)


def pair_check(m):
    for p, r in grid(m):
        t = r if r else m
        s, v = tau(p, r, m)
        w = v if v else m
        assert tau(s, v, m) == (p, r)
        a = ((p + t) % (m + 1) + 1, t)
        b = ((s + w) % (m + 1) + 1, w)
        assert b == other(a)
        j = (p + t + 1) % (m + 1)
        if j == 0:
            exp = (t, m)
        elif j <= t:
            exp = ((t + 1) % (m + 1), j)
        else:
            exp = (t, j - 1)
        assert ((s + w + 1) % (m + 1), w) == exp


def verify_route(m, g, H, stats):
    M = m + 1
    A, B, R, L, U, V = (Counter() for _ in range(6))
    G = grid(m)
    w, n = 0, 0
    cells = []
    src = set()

    def shift(p, r):
        return p % M, r % m

    def T(p, r):
        return tau(p % M, r % m, m)

    for (z, y, t), next_step in zip(g, g[1:] + g[:1]):
        a, b = STEPS[t]
        w += b
        n += a
        p, r = pos(z, y, m)
        assert (p, r) not in src
        src.add((p, r))
        end = pos(z + a, y + b, m)
        assert end == pos(*next_step[:2], m)
        if t == "R":
            R[end] += 1
            cells.append(cell((p + y + 1) % M + 1, y))
        elif t == "L":
            L[p, r] += 1
        elif t == "u":
            U[p, r] += 1
        elif t == "v":
            V[end] += 1
        elif t == "A":
            A[p, r] += 1
        elif t == "B":
            B[p, r] += 1
    assert w % m == n % M == 0
    w //= m
    n //= M
    assert n + w == 1
    P = len(cells)
    Q = sum(sum(c.values()) for c in (L, A, B))
    twins = P - len(set(cells))
    assert P - Q == M - w and set(cells) <= H

    def prod(X, Y):
        return sum(X[p, r] * Y[T(p, r)] for p, r in G)

    assert prod(R, R) == 2 * twins
    assert prod(U, U) == prod(V, V) == 0
    assert all(U[p, r] == 0 for p in (m, 0) for r in range(m))
    h, k, v, y = (Counter() for _ in range(4))
    lsave, bsave, as1, as2 = (Counter() for _ in range(4))
    for p, r in G:
        h[p, r] = R[p, r] - L[p, r] - A[p, r] - B[p, r]
        k[p, r] = R[p, r] - L[p, r] - A[shift(p + 1, r - 1)] - B[p, r]
        v[p, r] = U[p, r] - V[p, r] + A[shift(p + 1, r)] - B[shift(p, r + 1)]
        y[p, r] = U[p, r] - V[p, r] + A[p, r] - B[shift(p, r + 1)]
        lsave[p, r] = 2 * L[p, r] * (1 - R[T(p, r)])
        bsave[p, r] = 2 * B[p, r] * (1 - R[T(p, r)] - V[T(p, r - 1)])
        as1[p, r] = A[p, r] * (1 - R[T(p, r)] - U[T(p - 1, r)])
        as2[p, r] = A[p, r] * (1 - R[T(p - 1, r + 1)] - U[T(p, r)])
        assert min(lsave[p, r], bsave[p, r], as1[p, r], as2[p, r]) >= 0
    for H1, V1 in ((h, v), (k, y)):
        assert sum(V1.values()) == m * w
        for p, r in G:
            assert H1[p, r] - V1[p, r] == H1[shift(p + 1, r)] - V1[shift(p + 1, r - 1)]
        for p in range(M):
            assert sum(H1[p, r] - V1[p, r] for r in range(m)) == n
    I = prod(h, k) - prod(v, y)
    Z = sum((h[m, r] - v[m, r]) * (k[m, r] - y[m, r]) for r in range(m))
    assert I == 1 - w * w + Z
    extra = correction = zero = budget = needed = 0
    seen_u = False
    for r in range(m):
        b = R[m, r]
        l = L[0, r]
        u = A[shift(1, r - 1)]
        d = A[0, r]
        j = A[shift(0, r - 1)]
        c = R[0, r]
        p = c + V[shift(0, r - 1)]
        o = L[m, r]
        e = B[m, r]
        f = A[m, r]
        assert h[m, r] - v[m, r] == p - l - u - d
        assert k[m, r] - y[m, r] == p - l - u - j
        assert lsave[0, r] == 2 * l
        assert lsave[m, r] + bsave[m, r] == 2 * (o + e)
        assert as1[m, r] >= f * u and as2[m, r] >= f * (l + d)
        assert as1[shift(1, r - 1)] >= u * j and as2[shift(1, r - 1)] >= u * f
        assert as1[0, r] == d * (1 - b) and as2[0, r] == d * (1 - R[shift(0, r + 1)])
        v0, t0 = local(b, l, u, d, j, c, p, o, e, f)
        extra += d * (o + e)
        correction += d * (1 - j)
        zero += p - l - u - d
        budget += v0
        needed += t0
        if u:
            stats["u"] += 1
            seen_u = True
        if u and not p:
            stats["u0"] += 1
    savings = sum(sum(v.values()) for v in (lsave, bsave, as1, as2)) + extra
    if seen_u:
        stats["u_routes"] += 1
    assert n == zero
    assert savings >= budget >= needed == Z + correction - n
    assert I >= 2 * twins - 2 * Q + savings - correction
    assert 2 * twins - 2 * Q <= 2 - w - w * w
    assert len(H) >= m + w * (w - 1) // 2
    return w


def arrows(m, pattern):
    # U,D are permissions, not claims about whether an endpoint is open.
    U, D = set(), set()
    for r in range(1, m):
        for j in range(1, r + 1):
            U.add((j, r) if pattern & 1 else (r + 1, j))
            pattern >>= 1
            if j == r:
                D.update(((r, r), (r + 1, r)))
            else:
                D.add((j, r) if pattern & 1 else (r + 1, j))
                pattern >>= 1
    assert pattern == 0
    return U, D


def cell(p, r):
    return (p, r) if p <= r else (r, p - 1)


def primal(m, U, D, holes):
    # Reachability from all candidate first positions, represented by bit sets.
    f = [1 << i for i in range(m + 3)]
    f[0] = f[-1] = 0
    for r in range(1, m + 1):
        for p in range(1, m + 2):
            if cell(p, r) in holes:
                f[p] = 0
        if r == m:
            return any(f[p] & (3 << p) for p in range(1, m + 2))
        f = (
            [0]
            + [
                f[p]
                | (f[p - 1] if (p - 1, r) in U else 0)
                | (f[p + 1] if (p, r) in D else 0)
                for p in range(1, m + 2)
            ]
            + [0]
        )


def neighbours(v, m, U, D, holes):
    j, r = v
    if j == m + 1:
        return
    if cell(j + 1, r) in holes:
        yield (j + 1, r), "R"
    if j == 0:
        return
    yield (j - 1, r), "L"
    if r < m:
        yield (j - 1, r + 1), "A"
        if (j, r) not in D:
            yield (j, r + 1), "u"
    else:
        yield (j, 1), "A"
    if r > 1:
        yield (j - 1, r - 1), "B"
        if (j, r - 1) not in U:
            yield (j, r - 1), "v"
    else:
        yield (j - 1, m), "v"


def dual(m, U, D, holes):
    M = m + 1
    q = [(0, r) for r in range(1, m + 1)]
    pred = {v: None for v in q}
    for z in q:
        if z[0] == M:
            route = []
            b = z[1]
            while pred[z]:
                z, t = pred[z]
                route.append(((z[0] - z[1]) % M, z[1], t))
            route.reverse()
            while b != z[1]:
                route.append(((-b) % M, b, ("A" if b == m else "u")))
                b = b % m + 1
            return route
        for v, t in neighbours(z, m, U, D, holes):
            if v not in pred:
                pred[v] = z, t
                q.append(v)
    return None


def validate(m, labels, patterns, stats, tests=None):
    count = 0
    proof = 0
    seen = set()
    masks = range(1 << len(labels)) if tests is None else tests
    for i in patterns:
        U, D = arrows(m, i)
        for bits in masks:
            holes = {v for j, v in enumerate(labels) if bits & (1 << j)}
            p = primal(m, U, D, holes)
            g = dual(m, U, D, holes)
            assert p == (g is None)
            count += 1
            if g is not None:
                equivalent = tuple(g)
                if equivalent not in seen:
                    verify_route(m, g, holes, stats)
                    seen.add(equivalent)
                proof += 1
    print("m, instances, dual, distinct routes:", m, count, proof, len(seen))
    return count


def main():
    if not __debug__:
        raise RuntimeError("请保留断言")
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--all-four", action="store_true")
    args = parser.parse_args()
    rng = random.Random(104729)
    local_check()
    stats = Counter()
    total = 0
    for m in range(2, 11):
        pair_check(m)
        labels = list(combinations_with_replacement(range(1, m + 1), 2))
        if m <= 3 or m == 4 and args.all_four:
            total += validate(m, labels, range(1 << ((m - 1) ** 2)), stats)
        else:
            patterns = [rng.getrandbits((m - 1) ** 2) for _ in range(20)]
            masks = [rng.getrandbits(len(labels)) for _ in range(20)]
            total += validate(m, labels, patterns, stats, masks)
    print("verified", total, stats)


if __name__ == "__main__":
    main()
