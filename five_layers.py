"""Integer checks for 五层缺口与首标前的选择.md. Python 3.10+, no dependencies."""
from collections import Counter
from itertools import permutations, product
from random import Random

from bands import B, u
from circle_cap import data, tri
from pressure import R
from turn_strips import measure
from two_sides import bill, restrict


def table():
    small, pairs = {}, {}
    n = m = 0
    for z, s, a, e in product(range(7), repeat=4):
        if not (z < s <= a and e+z >= 6):
            continue
        n += 1
        x, y, _ = bill(5, z, s, a, e)
        j, k = max(x, y), min(x, y)
        d = 15+s-z-R(a, e, 9)
        if d <= 0:
            continue
        m += 1
        if not j:
            small[z, s, a, e] = d
            continue
        h = max(0, 15+s-z-R(a+(x <= y), e+(x > y), 9))
        assert k <= 1 and j <= 4 and d <= tri(j)+k
        assert j != 4 or k == 0
        assert h <= (4 if j == 4 else int(j == 3))
        b, c = pairs.get((j, k), (0, 0))
        pairs[j, k] = (max(b, d), max(c, h))
    assert small == {(0, 1, 2, 6): 4, (1, 2, 3, 5): 1,
                     (4, 5, 5, 3): 1, (5, 6, 6, 2): 4}
    assert n == 126 and m == 19
    print("table", n, m, sorted(pairs.items()), small)


def paths(F, G, mask):
    """Enumerate the nonempty paths, as a prefix of choices followed by a last."""
    if not mask:
        return
    bit = mask & -mask
    i = bit.bit_length()-1
    rest = mask-bit
    yield from paths(F, G, rest)
    yield ((i, 2),)
    for side, part in enumerate((F, G)):
        for tail in paths(F, G, rest & part[i]):
            yield ((i, side),)+tail


def pressure(s, v, z, F, G, t, stats):
    # Test the choice of the heaviest F-set before a mark instead of just
    # taking the F-prefix of the path that realizes a particular level.
    n, m = len(s), t+5
    costs = [(x, 1, x) for x in s]
    if z[0] == 5:
        F, G = (G[0],)+F[1:], (F[0],)+G[1:]
        costs[0] = (1, v[0], v[0])
    levels = [0]*n
    best = [0]*(n+1)
    tail = [0]*n
    paths_seen = []
    for path in paths(F, G, (1 << n)-1):
        h = sum(costs[i][d] for i, d in path)
        marks = tuple(i for i, d in path if d)
        paths_seen.append((h, marks))
        i = marks[0]
        levels[i] = max(levels[i], h)
        if path[0][0] == i:
            tail[i] = max(tail[i], h-t)
        if len(marks) == 1:
            value = sum(costs[w][0] for w, _ in path)
            best[i+1] = max(best[i+1], value)
    for i in range(n):
        best[i+1] = max(best[i], best[i+1])
        assert tail[i] <= (z[i] if i else 0)
    r = max(levels)
    assert r <= m
    loss = [0]*n
    gain = 0
    for L in range(t+1, r+1):
        i = next(k for k, h in enumerate(levels) if h >= L)
        assert levels[i] <= t+tail[i]+best[i]
        gain += best[i]
        loss[i] += L-t-best[i]
        assert all(h < L or marks[0] >= i for h, marks in paths_seen)
    assert all(w <= tri(c) for w, c in zip(loss, tail))
    assert sum(v)+sum(z[1:])+gain <= tri(r)
    assert sum(loss) <= sum(z[1:])
    stats['pressure'] += 1
    stats['paths'] += len(paths_seen)
    stats['repeated'] += int(any(x >= 2 for x in tail))


def test(s, p, F, t, stats):
    m = t+5
    keep = [i for i, x in enumerate(s) if u(x, p[i], t)]
    if not keep:
        return
    s, p, F = restrict(s, p, F, keep)
    n = len(s)
    G = tuple(((1 << n)-(2 << i)) ^ f for i, f in enumerate(F))
    r, b, g = measure(s, F)
    _, u0, u1 = measure(tuple(x+1 for x in s), F)
    assert r <= m and all(max(s[i]-1, u0[i]-1) <= p[i] < m
                          and s[i]+max(u1[i]-1, 0) <= m for i in range(n))
    z = [max(0, q+1-t) for q in p]
    v = [x-y for x, y in zip(s, z)]
    w = sum(z[i]+max(0, tri(s[i]-1)-tri(b[i])) for i in range(1, n))
    X, Y = m-g[0], m-b[0]
    a, e, l = (min(x, 6) for x in (X, Y, s[0]))
    debt = 15+l-z[0]-R(a, e, 9)
    assert R(X, Y, m)+sum(v[1:])+w <= tri(m)
    assert sum(v) <= B(m, t)
    stats['words'] += 1
    if z[0] in (0, 5) and w <= 3 and n <= 12:
        pressure(s, v, z, F, G, t, stats)
    if debt <= 0:
        return
    x, y, _ = bill(5, z[0], l, a, e)
    j, k = max(x, y), min(x, y)
    if not j:
        stats['zero'] += 1
        return
    stats['saturated'] += 1
    side = G[0] if x > y else F[0]
    ends = set()
    for path in paths(F, G, side):
        h = sum(1 if d == 1 else s[i] for i, d in path)
        assert h <= t+j
        if h == t+j:
            assert all(d == 1 for _, d in path[:-1])
            ends.add(path[-1][0])
            if s[path[-1][0]] <= t+1:
                assert sum(z[i] for i, _ in path) >= tri(j)
    assert ends
    if any(s[i] <= t+1 for i in ends):
        assert w >= debt
        stats['direct'] += 1
        return
    stats['cut'] += 1
    stats['many'] += int(len(ends) > 1)
    shorter = tuple(x-(i in ends) for i, x in enumerate(s))
    _, b2, g2 = measure(shorter, F)
    assert b2[0]+(x > y) <= b[0] and g2[0]+(x <= y) <= g[0]
    w2 = sum(shorter[1:])-sum(v[1:])
    cost = R(m-g2[0], m-b2[0], m)
    assert cost+sum(v[1:])+w2 <= tri(m)
    assert w >= debt or w2 >= 15+l-z[0]-R(a+(x <= y), e+(x > y), 9)


def word(w, signs, stats):
    F = data(w, signs)
    s = tuple(map(abs, signs))
    _, b, g = measure(tuple(x+1 for x in s), F)
    p = tuple(max(x-1, q-1) for x, q in zip(s, b))
    m = max(9, max(x+max(0, q-1) for x, q in zip(s, g)), max(p)+1)
    test(s, p, F, m-5, stats)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Do not use -O")
    table()
    stats = Counter()
    for n in range(1, 5):
        for a in permutations(range(2, n+1)):
            for d in product((1, -1), repeat=n-1):
                w = (1,)+tuple(i*j for i, j in zip(a, d))
                for signs in product((1, -2, 3, -5, 6, -8), repeat=n):
                    word(w, signs, stats)
    print("small", dict(stats))
    rng = Random(983211)
    stats = Counter()
    for _ in range(12000):
        n = rng.randint(2, 11)
        w = tuple(i*rng.choice((1, -1)) for i in rng.sample(range(1, n+1), n))
        signs = tuple(rng.randint(1, 10)*rng.choice((1, -1)) for _ in w)
        word(w, signs, stats)
    print("random", dict(stats))
    stats = Counter()
    for t in range(4, 10):
        for b in (1, 2):
            s = (b, 3, 2)+(1,)*t
            F = ((1 << len(s))-2,)+(0,)*(len(s)-1)
            p = tuple(max(x-1, y) for x, y in zip(s, measure(s, F)[1]))
            test(s, p, F, t, stats)
    print("two positive tails", dict(stats))
