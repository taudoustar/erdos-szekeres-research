"""Checks for 末尾四层与六层缺口.md. Python 3.10+, standard library."""
from collections import Counter
from itertools import permutations, product
from random import Random

from bands import u
from circle_cap import data, tri
from five_layers import paths
from pressure import R, solve
from turn_strips import measure
from two_sides import bill, restrict


def threshold(h):
    return 3 if h == 4 else 2


def preliminary():
    counts = Counter()
    for z, s, x, y in product(range(8), repeat=4):
        if not (z < s <= x and y+z >= 7):
            continue
        v = s-z
        a, b = sorted((x, y))
        debt = 21+v-R(a, b, 10)
        d = a+b-6
        if debt <= 0:
            counts['area'] += 1
        elif a >= 2 and R(a, d, 4+a) >= tri(a)+v+(6-a)//2:
            counts['short'] += 1
        else:
            g, f, _ = bill(6, z, s, x, y)
            assert max(f, g) == 6-a and tri(f)+tri(g) >= debt
            c, e = sorted((a+1, b))
            assert (c >= 5 and R(c, e, 10) >= 21+v or
                    2 <= c <= 4 and R(c, c+e-6, 4+c) >= tri(c)+v+(6-c)//2)
            counts['cut'] += 1
    assert sum(counts.values()) == 210
    print("independent table", dict(counts))


def payment(s, v, F0, t, caps, stats):
    """Expand the actual rectangles and check every chosen layer."""
    n = len(s)
    m = t+6
    caps = sorted(caps)
    (a, mask), (b, _) = caps
    assert 2 <= a <= 4 and a+b >= 8+v[0]
    h = 6-a
    q = threshold(h)
    z = [x-y for x, y in zip(s, v)]
    F = list(F0)
    F[0] = mask
    costs = [(a, v[0]+2, t+a)]
    for i in range(1, n):
        if z[i] >= q:
            F[i] ^= (1 << n)-(2 << i)
            costs.append((1, v[i], v[i]))
        else:
            costs.append((s[i], 1, s[i]))
    F = tuple(F)
    G = tuple(((1 << n)-(2 << i)) ^ f for i, f in enumerate(F))
    A, D, C = tuple(zip(*costs))
    H = [0]*n
    # A path with only its last block marked is precisely an F-clique.
    best = [(0, ())]*(n+1)
    for path in paths(F, G, (1 << n)-1):
        value = sum(costs[i][d] for i, d in path)
        first = next(i for i, d in path if d)
        H[first] = max(H[first], value)
        if first == path[-1][0]:
            choice = tuple(i for i, _ in path)
            best[first+1] = max(best[first+1], (sum(A[i] for i in choice), choice))
        stats['paths'] += 1
    for i in range(n):
        best[i+1] = max(best[i+1], best[i])
    r = max(H)
    assert H[0] == t+a and r == solve(F, A, D, C)[0] <= m
    increase = [0]*n
    charge = [0]*n
    gain = 0
    for L in range(t+a+1, r+1):
        i = next(i for i, value in enumerate(H) if value >= L)
        w, Q = best[i]
        assert i and w >= a
        for k in Q:
            increase[k] += 1
        gain += w
        j = L-t-a
        extra = int((h == 4 and j in (1, 3)) or (h == 3 and j == 1))
        if z[i] >= q:
            assert L <= t+w or L+z[i] <= m
        else:
            assert L <= t+w+z[i]
        charge[i] += max(0, L-t-w-extra)
        stats['layers'] += 1
    assert all(charge[i] <= (z[i] if z[i] < q else 0) for i in range(1, n))
    paid = sum(x for x in z[1:] if x < q)
    assert tri(r-t) <= tri(a)+gain+h//2+paid
    D2 = [x+y for x, y in zip(D, increase)]
    C2 = [x+y for x, y in zip(C, increase)]
    assert solve(F, A, D2, C2)[0] == r
    total = sum(R(x, y, c) for x, y, c in zip(A, D2, C2))
    assert total == R(a, v[0]+2, t+a)+sum(v[1:])+paid+gain <= tri(r)
    assert R(a, v[0]+2, t+a) >= tri(a)+v[0]+h//2
    stats['paid'] += 1


def check(s, p, F, t, stats):
    keep = [i for i, x in enumerate(s) if u(x, p[i], t)]
    if not keep:
        return
    s, p, F = restrict(s, p, F, keep)
    n, m = len(s), t+6
    G = tuple(((1 << n)-(2 << i)) ^ f for i, f in enumerate(F))
    r, B, C = measure(s, F)
    _, P, Q = measure([x+1 for x in s], F)
    assert r <= m and all(max(s[i]-1, P[i]-1) <= p[i] < m and
                          s[i]+max(0, Q[i]-1) <= m for i in range(n))
    z = [max(0, q+1-t) for q in p]
    v = [x-y for x, y in zip(s, z)]
    w = sum(z[i]+max(0, tri(s[i]-1)-tri(B[i])) for i in range(1, n))
    caps = sorted([(m-C[0], F[0]), (m-B[0], G[0])])
    (a, _), (b, _) = caps
    assert min(v) >= 1 and a+b >= 7+v[0]
    assert sum(v) <= tri(m)-21 and R(a, b, m)+sum(v[1:])+w <= tri(m)
    stats['words'] += 1
    if a >= 5:
        assert R(a, b, m) >= 21+v[0]
        stats['large'] += 1
        return
    if a >= 2 and a+b >= 8+v[0]:
        payment(s, v, F, t, caps, stats)
        return
    stats['locked'] += 1
    for i, (x, mask) in enumerate(caps):
        if x >= 6:
            continue
        j = 6-x
        assert measure([y+1 for y in s], F)[1 if mask == G[0] else 2][0] == t+j+1
        ends = set()
        for path in paths(F, G, mask):
            length = sum(1 if d == 1 else s[k] for k, d in path)
            assert length <= t+j
            if length == t+j:
                assert all(d == 1 for _, d in path[:-1])
                ends.add(path[-1][0])
        assert ends
        q = 3 if a == 1 else 2
        if any(s[k] < t+q for k in ends):
            continue
        # The first block is given one extra unit on this side.
        stats['raised'] += 1
        changed = caps.copy()
        changed[i] = (x+1, mask)
        a1 = min(y for y, _ in changed)
        if a1 >= 5:
            shorter = [y-(k in ends) for k, y in enumerate(s)]
            _, B2, C2 = measure(shorter, F)
            assert R(m-C2[0], m-B2[0], m) >= 21+v[0]
        else:
            assert threshold(6-a1) == q
            payment(s, v, F, t, changed, stats)
        return
    assert R(a, b, m)+w >= 21+v[0]
    stats['direct'] += 1


def word(w, signs, stats):
    s = tuple(map(abs, signs))
    F = data(w, signs)
    _, B, C = measure([x+1 for x in s], F)
    p = tuple(max(x-1, b-1) for x, b in zip(s, B))
    m = max(10, max(p)+1, max(x+max(0, c-1) for x, c in zip(s, C)))
    check(s, p, F, m-6, stats)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Do not use -O")
    preliminary()
    stats = Counter()
    for n in range(1, 5):
        for a in permutations(range(2, n+1)):
            for d in product((1, -1), repeat=n-1):
                w = (1,)+tuple(i*j for i, j in zip(a, d))
                for signs in product((1, -2, 3, -5, 7, -9), repeat=n):
                    word(w, signs, stats)
    print("small", dict(stats))
    rng = Random(32102)
    stats = Counter()
    for _ in range(9000):
        n = rng.randint(3, 11)
        w = tuple(i*rng.choice((1, -1)) for i in rng.sample(range(1, n+1), n))
        signs = tuple(rng.randint(1, 10)*rng.choice((1, -1)) for _ in w)
        word(w, signs, stats)
    print("random", dict(stats))
