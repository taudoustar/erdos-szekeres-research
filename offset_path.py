"""多格平移的三角格。核对路径、拆开的对偶长跳及重复顶点计数。"""
from argparse import ArgumentParser
from adjacent_check import STEPS, local, pos, tau, grid, cell, arrows
from random import Random
from collections import Counter
from itertools import combinations_with_replacement


def verify_route(m, g, H, stats):
    M = m + 1
    A, B, R, L, U, V = (Counter() for _ in range(6))
    G = grid(m)
    w, n = 0, 0
    cells = []
    virtual = 0
    src = set()

    def shift(p, r):
        return p % M, r % m

    def T(p, r):
        return tau(p % M, r % m, m)

    for (z, y, t), next_step in zip(g, g[1:] + g[:1]):
        a, b = STEPS["R" if t == "E" else t]
        w += b
        n += a
        p, r = pos(z, y, m)
        if (p, r) in src:
            assert r == 1 and 0 <= p <= m-2
        src.add((p, r))
        if t in ("L", "A", "B"):
            assert (p+y+1) % M != 1
        end = pos(z + a, y + b, m)
        assert end == pos(*next_step[:2], m)
        if t == "E":
            R[end] += 1
            virtual += 1
        elif t == "R":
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
    P = len(cells) + virtual
    Q = sum(sum(c.values()) for c in (L, A, B))
    twins = len(cells) - len(set(cells))
    assert P - Q == M - w and set(cells) <= H

    def prod(X, Y):
        return sum(X[p, r] * Y[T(p, r)] for p, r in G)

    assert prod(R, R) >= 2 * twins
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
    assert len(H) + virtual >= m + w * (w - 1) // 2
    return w


def find_path(m, up, down, holes, d):
    """Return a list of positions. Cells and positions are numbered from 1."""
    # Bit i means that the starting position can be i.
    init = [1 << i for i in range(m + 3)]
    init[0] = init[-1] = 0
    prev = init
    layers = []
    for r in range(1, m + 1):
        now = [0] * (m + 3)
        for j in range(1, m + 2):
            if cell(j, r) in holes:
                continue
            now[j] = prev[j]
            if (j - 1, r - 1) in up:
                now[j] |= prev[j - 1]
            if (j, r - 1) in down:
                now[j] |= prev[j + 1]
        layers.append(now)
        prev = now
    for j in range(1, m + 1):
        starts = prev[j] & (-1 << (j + d + 1))
        if not starts:
            continue
        start = starts & -starts
        res = [j]
        for r in range(m - 1, 0, -1):
            if layers[r - 1][j] & start:
                pass
            elif (j - 1, r) in up and layers[r - 1][j - 1] & start:
                j -= 1
            else:
                assert (j, r) in down and layers[r - 1][j + 1] & start
                j += 1
            res.append(j)
        res.reverse()
        cells = [cell(j, r) for r, j in enumerate(res, 1)]
        assert len(set(cells)) == m and not set(cells) & holes
        assert cells[0][1] - cells[-1][0] >= d
        assert res[0] - res[-1] >= d + 1
        return res
    return None


def neighbours(m, up, down, holes, d, v):
    j, r = v
    if j == m + 1:
        return
    if cell(j + 1, r) in holes:
        yield (j + 1, r), "R"
    if r == 1 and j == 1 and d > 1:
        yield (d + 1, 1), "C"
    if not j:
        return
    yield (j - 1, r), "L"
    if r < m:
        yield (j - 1, r + 1), "A"
        if (j, r) not in down:
            yield (j, r + 1), "u"
    elif j < m and j <= m - d:
        yield (j + d + 1, 1), "J"
    if r > 1:
        yield (j - 1, r - 1), "B"
        if (j, r - 1) not in up:
            yield (j, r - 1), "v"



def obstruction(m, up, down, holes, d):
    assert (1, 1) in holes
    M = m + 1
    q = [(0, r) for r in range(1, m + 1)]
    pred = {v: None for v in q}
    for z in q:
        if z[0] == M:
            route = []
            b = z[1]
            while pred[z]:
                z, t = pred[z]
                if t == "J":
                    for k in range(d, 0, -1):
                        route.append((z[0]+k-1, 1, "E"))
                    t = "u"
                elif t == "C":
                    for k in range(d, 1, -1):
                        route.append((k - 1, 1, "E"))
                    t = "R"
                route.append(((z[0] - z[1]) % M, z[1], t))
            route.reverse()
            while b != z[1]:
                if b == 1:
                    route.extend([(m, 1, "R"), (0, 1, "v")])
                    b = m
                else:
                    route.append(((-b) % M, b, "v"))
                    b -= 1
            return route
        for v, t in neighbours(m, up, down, holes, d, z):
            if v not in pred:
                pred[v] = z, t
                q.append(v)
    return None


def extra(d):
    return (d + 1)*(d + 2)//2


def credit(m, d):
    stop = extra(d)
    return m - 1 if m == stop else min(m, stop)


def check(m, d, up, down, holes, stats):
    assert 0 <= d < m
    closed = holes | {(1, 1)}
    path = find_path(m, up, down, closed, d)
    route = obstruction(m, up, down, closed, d)
    stats["cases"] += 1
    assert (path is None) == (route is not None)
    if path:
        stats["success"] += 1
        assert not (set(cell(j, r) for r, j in enumerate(path, 1)) & closed)
        return
    stats["dual"] += 1
    virtual = sum(t == "E" for _, _, t in route)
    stats["with_extra"] += virtual > 0
    stats["repeated"] += len({(p, r) for p, r, _ in route}) < len(route)
    w = verify_route(m, route, closed, stats)
    assert virtual <= d*(w + 1)
    if not holes and d:
        assert virtual <= d*(w + 1) - 1
    assert len(holes) >= m - credit(m, d)
    stats["largest_w"] = max(stats["largest_w"], w)


def extremal(m, d):
    """Build the selected cells and forbidden decreases. Markers count from 1."""
    limit = extra(d)
    allowed = credit(m, d)
    holes = {(1, j) for j in range(allowed + 1, m + 1)}
    b = int(limit <= m)
    marks = set()
    for step in range(d, 0, -1):
        b += step
        marks.add(b)
    assert b + d + 1 == limit + int(limit <= m)
    up, down = set(), set()
    for r in range(1, m):
        for j in range(1, r + 1):
            up.add((r + 1, j))
            if j == r:
                down.update(((r, r), (r + 1, r)))
            elif j in marks:
                down.add((r + 1, j))
            else:
                down.add((j, r))
    return holes, marks, up, down


def longest_drop(m, holes, marks):
    """Independently maximize s-t along all length-m red-then-blue paths.

    Cells are ordered by increasing sum, then by the number of marks below
    the first coordinate and then by decreasing first coordinate. Colour by
    the larger increment, using red in case of equality.
    """
    def key(u):
        x, y = u
        return x + y, sum(a < x for a in marks), -x
    cells = sorted(set(combinations_with_replacement(range(1, m + 1), 2)) - holes,
                   key=key)
    red, blue = {}, {}
    best = None
    for (x, y) in cells:
        hi = y if x == 1 else 0
        lo = 0
        for (a, b), val in red.items():
            dx, dy = x - a, y - b
            if dx >= dy:
                assert dx > 0
                if dx == 1:
                    assert abs(dy) <= 1 and (dy >= 0 or a in marks)
                    hi = max(hi, val)
            else:
                assert dy > 0
                if dy == 1:
                    assert abs(dx) <= 1 and (dx >= 0 or x not in marks)
                    lo = max(lo, blue[a, b])
        if x == y:
            lo = max(lo, hi)
        red[x, y], blue[x, y] = hi, lo
        if y == m and lo:
            best = max(best, lo - x) if best is not None else lo - x
    return best


def test_extremal():
    count = tight = 0
    for d in range(13):
        for m in range(2, extra(d) + 14):
            holes, marks, up, down = extremal(m, d)
            assert m - len(holes) == credit(m, d)
            assert find_path(m, up, down, holes, d) is None
            if m <= 26:
                v = longest_drop(m, holes, marks)
                assert v is None or v < d
            if m == extra(d):
                assert holes == {(1, m)}
                assert find_path(m, up, down, set(), d) is not None
                tight += 1
            count += 1
    print("extremal instances", count, "critical full panels", tight)


def simulate(m, n, stats):
    rng = Random(137*m)
    labels = list(combinations_with_replacement(range(1, m + 1), 2))
    for trial in range(n):
        d = rng.randrange(min(m, 10))
        pat = rng.getrandbits((m - 1)**2)
        up, down = arrows(m, pat)
        holes = set(rng.sample(labels, rng.randrange(0, 3*m)))
        if trial % 3 == 1:
            holes = {p for p in labels if rng.randrange(100) < 30}
        if trial % 3 == 2:
            holes = set(rng.sample(labels, rng.randrange(m)))
        check(m, d, up, down, holes, stats)


def main():
    if not __debug__:
        raise RuntimeError("Do not turn off assertions.")
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--rounds", type=int, default=500)
    args = parser.parse_args()
    test_extremal()
    stats = Counter()
    for m in (8, 9, 10, 12, 14, 15, 18, 21, 25, 32, 41, 50):
        simulate(m, args.rounds, stats)
    print(dict(stats))


if __name__ == "__main__":
    main()
