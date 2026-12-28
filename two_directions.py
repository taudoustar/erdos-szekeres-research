"""Reproducible arithmetic and integer-coordinate checks for 两个方向的交替二分.md.
Run with Python 3.10 or newer, from the folder containing rotation_balls.py.
"""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, product
from math import comb
from random import Random

from rotation_balls import B, C, G, J, edges, length, polygon


def score(m, h, z):
    return 2**m + sum(G(m, h[i], h[(i+1) % 4], z[i])-B(m, h[i]) for i in range(4))


def rotate(h, n=1):
    return h[n:] + h[:n]


def regular(m, h, z):
    return min(m, *h, *z) >= 0 and min(h[0]+h[2], h[1]+h[3]) >= m and all(
        h[i] <= z[i]+z[i-1] for i in range(4))


def margin(m, h, z, j, cnt):
    """Normalize one possible excess, cyclically making it the first coordinate."""
    h, z = rotate(h, j), rotate(z, j)
    val = score(m, h, z)
    if h[0] > z[0]+z[3]:
        assert h[0] == z[0]+z[3]+1
        h = (h[0]-1,) + h[1:]
        if h[0]+h[2] < m:
            m -= 1
            cnt["extra + dimension drop"] += 1
        else:
            cnt["extra"] += 1
    assert regular(m, h, z)
    assert 1 <= score(m, h, z) <= val
    return val


def compare_gap(m, p, k, q, x, b, c, u, cnt):
    """Check (6) and, in its nontrivial case, (8)-(11) independently."""
    t = x+u
    e = t+k
    r = m-e
    assert r >= 1 and p+q >= m
    b0, c0 = p-x-1, q-u
    assert 0 <= b0 <= b and 1 <= c0 <= c
    small = x, b0, c0, u
    z = x, b, c, u
    m0 = score(m, (m-k, p, k, q), small)
    m1 = score(m, (m-k-1, p, k, q), small)
    goal = score(e, (t, p, k, q), small)
    assert max(m0, m1) >= goal and (r > 1 or m0 >= goal)
    cnt["gap comparisons"] += 1
    if max(b0, c0) < k:
        cnt["two finite cuts"] += 1
        a, h = k-b0, c0
        assert 1 <= a <= h < k

        def left(s, i):
            return comb(s+i, s)

        def right(s, i):
            return comb(s+k-i, s)

        first = left(x, h)*right(u, h)
        first += sum(left(x, i)*(right(u, i)-right(u, i+1)) for i in range(a, h))
        assert first == goal
        low = sum(left(x, i)*right(u+r-1, i) for i in range(a, h+1))
        excess = sum(left(x+s, h)*right(u+r-s, h+1) for s in range(1, r))
        assert low-excess == m0
        assert m1 == left(x+r-1, h)*right(u, h)
        mult, denom = right(u+r-1, h), right(u, h)
        assert denom*m0 >= mult*goal - (mult-denom)*m1
    i = m-k-int(m0 < goal)
    assert score(m, (i, p, k, q), z) >= score(e, (t, p, k, q), z)
    cnt["second choice needed"] += (m0 < goal)
    return i


def merge(m, h, z, x, y, u, v, i0, j0, cnt):
    assert regular(m, h, z)
    l, p, k, q = h
    a, b, c, d = z
    assert 0 <= x < a and 0 <= v < c and 0 <= y <= b and 0 <= u <= d
    assert x+y == p-1 and u+v == q-1
    t, s = x+u, y+v
    assert 0 <= i0 < l and 0 <= j0 < k and i0+j0 < m and i0 <= t and j0 <= s
    n = min(m, l+k-1)
    assert score(m, h, z) >= score(n, h, z)
    if s < n-l:
        return merge(m, rotate(h, 2), rotate(z, 2), v, u, y, x, j0, i0, cnt)
    zl, zr = (x, b, c, u), (a, y, v, d)
    if t < n-k:
        i = compare_gap(n, p, k, q, x, b, c, u, cnt)
        j = n-1-i
        assert j0 <= j <= s and j+l >= n and i >= i0
        hl = (t, p, k, q)
        left = score(n, (i, p, k, q), zl)
        assert left >= margin(t+k, hl, zl, 1, cnt)
        right = margin(n, (l, p, j, q), zr, 3, cnt)
    else:
        i = max(i0, n-k, n-s-2)
        j = n-1-i
        assert i0 <= i <= t+1 and j0 <= j <= s+1 and j+l >= n
        left = score(n, (i, p, k, q), zl)
        right = score(n, (l, p, j, q), zr)
        assert left >= margin(n, (min(i, t), p, k, q), zl, 1, cnt)
        assert right >= margin(n, (l, p, min(j, s), q), zr, 3, cnt)
    assert left+right == score(n, h, z)
    cnt["merges"] += 1
    cnt["initial dimension drop"] += n < m


def arithmetic(rng, rounds):
    cnt = Counter()
    for m in range(1, 9):
        for i, j, a in product(range(m+3), repeat=3):
            assert G(m, i, j, a)-G(m-1, i, j, a) == G(m-1, i-1, j-1, a-1)
        for k in range(m):
            for x in range(m-k):
                for u in range(m-k-x):
                    for b in range(m+2):
                        for c in range(1, m+2):
                            p, q = x+b+1, u+c
                            if p+q >= m:
                                compare_gap(m, p, k, q, x, b, c, u, cnt)
    for _ in range(rounds):
        m = rng.randrange(1, 31)
        l = rng.randint(1, m+2)
        k = rng.randint(max(1, m-l), m+2)
        p = rng.randint(1, m+2)
        q = rng.randint(max(1, m-p), m+2)
        x = rng.randrange(p)
        v = rng.randrange(q)
        u, y = q-1-v, p-1-x
        a = rng.randint(x+1, m+3)
        c = rng.randint(v+1, m+3)
        b = rng.randint(max(y, k-c), m+3)
        d = rng.randint(max(u, l-a), m+3)
        i0 = rng.randint(0, min(m-1, l-1, x+u))
        j0 = rng.randint(0, min(m-1-i0, k-1, y+v))
        merge(m, (l, p, k, q), (a, b, c, d), x, y, u, v, i0, j0, cnt)
    print("arithmetic", dict(cnt))


def check_straddle():
    count = 0
    for m in range(2, 15):
        for p in range(1, m):
            for i in range(m-p):
                for h in range(i+1, m+1):
                    upper = C(m, i, p)+J(m, h, p)
                    q = max(h, i+2, m-p)
                    for l in range(h, m+1):
                        for a in range(1, l+1):
                            d = max(h, l-a)
                            assert upper <= G(m, l, p, a)+G(m, l, q, d)-B(m, l)
                            count += 1
    print("interleaved comparisons", count)

def direction_data(points):
    pts = tuple(sorted(points))
    n = len(pts)
    assert len(set(x for x, _ in pts)) == len(set(y for _, y in pts)) == n
    seq = edges(pts)
    t = sum(pts[g[0][0]][1] > pts[g[0][1]][1] for g in seq)
    d, a = seq[:t], seq[t:]
    b, c = [[(j, i) for i, j in g] for g in d], [[(j, i) for i, j in g] for g in a]
    h = tuple(length(n, chain) for chain in (d+a, a+b, b+c, c+d))
    z = tuple(length(n, chain) for chain in (a, b, c, d))
    return polygon(n, seq)-1, h, z


def sign(x, y, z):
    det = (y[0]-x[0])*(z[1]-x[1])-(y[1]-x[1])*(z[0]-x[0])
    assert det
    return 1 if det > 0 else -1


def decomposition(points, orders):
    """Test the necessary repeated-group signs, allowing the weaker split."""
    @lru_cache(None)
    def visit(group):
        if len(group) == 1:
            return next(iter(group))
        for index, order in enumerate(orders):
            row = [v for v in order if v in group]
            for cut in range(1, len(row)):
                left, right = row[:cut], row[cut:]
                signs = set()
                for i, j, k in combinations(row, 3):
                    if i in left and k in right:
                        signs.add(sign(points[i], points[j], points[k])*(1 if j in left else -1))
                        if len(signs) > 1:
                            break
                if len(signs) < 2:
                    a = visit(frozenset(left))
                    if a is not None:
                        b = visit(frozenset(right))
                        if b is not None:
                            return index, a, b
        return None
    return visit(frozenset(range(len(points))))


def axes(points):
    return tuple(tuple(sorted(range(len(points)), key=lambda i: points[i][t])) for t in (0, 1))


def all_orders(points):
    """One projection order up to reversal for each open interval."""
    order = list(axes(points)[0])
    groups = edges(tuple(points[t] for t in order))
    initial = order.copy()
    for group in groups:
        yield tuple(order)
        for s, t in group:
            u, v = order.index(initial[s]), order.index(initial[t])
            assert abs(u-v) == 1
            order[u], order[v] = order[v], order[u]
    assert order == initial[::-1]


def joined(x, y, axis, sense):
    """The two coordinate orders see a strict split, high or low on axis."""
    size = 1+max(max(v[t] for v in x+y)-min(v[t] for v in x+y) for t in range(2))
    factors = (4*size, sense*40*size**2)
    dx, dy = (factors[1], factors[0]) if axis else factors
    return x+tuple((a+dx, b+dy) for a, b in y)


def mixed(n, rng):
    if n == 1:
        return ((0, 0),)
    k = rng.randrange(1, n)
    return joined(mixed(k, rng), mixed(n-k, rng), rng.randrange(2), rng.choice((-1, 1)))


def interleaved(n, rng):
    """All internal slopes are negative. Cross slopes lie on both sides of zero."""
    from rotation_balls import random_tree

    def tilt(P):
        height = max(y for _, y in P)-min(y for _, y in P)
        return tuple((x, 4*(y-(height+2)*x)) for x, y in P)
    k = rng.randrange(1, n)
    left, right = tilt(random_tree(k, rng)), tilt(random_tree(n-k, rng))
    low = min(y for _, y in left)-max(y for _, y in right)
    high = max(y for _, y in left)-min(y for _, y in right)
    dy = rng.randrange(low+1, high, 4)
    shift = 2*(high-low+n)
    return left+tuple((x+shift, y+dy) for x, y in right), k


def geometric(rng, rounds):
    cnt = Counter()
    for t in range(rounds):
        n = rng.randint(4, 15)
        if t % 2:
            pts = mixed(n, rng)
        else:
            pts, k0 = interleaved(n, rng)
        tree = axis_tree(pts)
        assert tree is not None
        m, h, z = direction_data(pts)
        assert regular(m, h, z)
        val = score(m, h, z)
        assert val >= n
        if not t % 2:
            l_len = direction_data(pts[:k0])[1][0] if k0 > 1 else 0
            r_len = direction_data(pts[k0:])[1][2] if n-k0 > 1 else 0
            if r_len == h[1] or l_len == h[3]:
                assert not (r_len == h[1] and l_len == h[3])
                cnt["common cut"] += 1
        prior = min(C(m, h[i], h[i+2]) for i in range(2))
        separate = min(G(m, h[i], h[(i+1) % 4], z[i]) for i in range(4))
        triples = min(G(m, h[i], h[i-1], z[i-1])
                      + G(m, h[i], h[(i+1) % 4], z[i])-B(m, h[i]) for i in range(4))
        cnt["strict improvement"] += val < min(prior, separate, triples)
        cnt["trees"] += 1
        for _ in range(4):
            out = tuple(x+rng.randrange(4) for x in z)
            up = tuple(rng.randint(h[i], out[i]+out[i-1]) for i in range(4))
            dim = rng.randint(m, min(up[0]+up[2], up[1]+up[3]))
            assert regular(dim, up, out) and n <= score(dim, up, out)
            cnt["relaxed states"] += 1
    print("geometry", dict(cnt))

def axis_tree(points):
    slopes = []
    for axis in (0, 1):
        mapping = {}
        for i, j in combinations(range(len(points)), 2):
            dx = points[j][0]-points[i][0]
            dy = points[j][1]-points[i][1]
            mapping[i, j] = mapping[j, i] = Fraction(dy, dx) if axis == 0 else Fraction(-dx, dy)
        slopes.append(mapping)
    orders = axes(points)

    @lru_cache(None)
    def go(group):
        if len(group) == 1:
            return next(iter(group))
        for index, order in enumerate(orders):
            row = [v for v in order if v in group]
            for cut in range(1, len(row)):
                left, right = row[:cut], row[cut:]
                block = [slopes[index][i, j] for i in left for j in right]
                inside = [slopes[index][i, j] for part in (left, right)
                          for i, j in combinations(part, 2)]
                if not inside or max(block) < min(inside) or min(block) > max(inside):
                    a = go(frozenset(left))
                    if a is not None:
                        b = go(frozenset(right))
                        if b is not None:
                            return index, a, b
        return None
    return go(frozenset(range(len(points))))

WITNESS = ((2, 4), (3, 2), (6, 3), (7, 1), (9, 0), (10, 7))


def example():
    p = WITNESS
    data = direction_data(p)
    tree = axis_tree(p)
    assert tree is not None
    orders = list(all_orders(p))
    assert all(decomposition(p, [order]) is None for order in orders)
    assert len(orders) == 13 and data == (3, (3, 2, 2, 3), (2, 2, 1, 2))
    print("six points", tree, len(orders), data, score(*data))


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--test", action="store_true")
    parser.add_argument("--merges", type=int, default=30000)
    parser.add_argument("--sets", type=int, default=2500)
    args = parser.parse_args()
    example()
    if args.test:
        arithmetic(Random(222), args.merges)
        check_straddle()
        geometric(Random(13), args.sets)




