"""Checks for 七层缺口与相邻损失.md, Python 3.10+, standard library."""
from collections import Counter
from itertools import permutations, product
from random import Random

from bands import u
from circle_cap import data, tri
from five_layers import paths
from pressure import R, solve
from turn_strips import measure
from two_sides import restrict


def prepare(s, z, beta, F0, t, caps, rare=False):
    """Use the decisions in chronological order. A prefix never uses a later cost."""
    n = len(s)
    v = [x-y for x, y in zip(s, z)]
    F = list(F0)
    a, F[0] = caps[0]
    b = caps[1][0]
    more = 2
    assert rare == (a == 5)
    assert a+b >= 7+v[0]+more
    costs = [(a, v[0]+more, t+a)]
    best = [0, a]
    flipped = set()
    q = {2: 4, 3: 3, 4: 2, 5: 10}[a]
    cliques = [(0, (1 << n)-1), (a, F[0])]
    for i in range(1, n):
        if z[i] >= q and not (a == 2 and best[i] >= 6):
            F[i] ^= (1 << n)-(2 << i)
            costs.append((1, v[i], v[i]))
            flipped.add(i)
        else:
            cut = a == 2 and (z[i] >= 4 or
                  z[i] == 3 and s[i] == t+3 and beta[i] < t+2)
            x = s[i]-cut
            assert x >= v[i]
            costs.append((x, 1, x))
        cliques.extend([(w+costs[i][0], mask & F[i])
                        for w, mask in cliques if mask >> i & 1])
        best.append(max(w for w, _ in cliques))
    return tuple(F), tuple(zip(*costs)), flipped, best


def payment(s, z, beta, F0, t, caps, stats, rare=False):
    m, n = t+7, len(s)
    v = [x-y for x, y in zip(s, z)]
    F, (A, D, C), flipped, best = prepare(s, z, beta, F0, t, caps, rare)
    G = tuple(((1 << n)-(2 << i)) ^ f for i, f in enumerate(F))
    H = [0]*n
    Q = [(0, ())]*(n+1)
    for path in paths(F, G, (1 << n)-1):
        L = sum((A, D, C)[d][i] for i, d in path)
        first = next(i for i, d in path if d)
        H[first] = max(H[first], L)
        if first == path[-1][0]:
            seq = tuple(i for i, _ in path)
            Q[first+1] = max(Q[first+1], (sum(A[i] for i in seq), seq))
        stats['paths'] += 1
    r = max(H)
    a = A[0]
    assert H[0] == t+a and solve(F, A, D, C)[0] == r <= m
    for i in range(n):
        Q[i+1] = max(Q[i+1], Q[i])
        assert best[i+1] == Q[i+1][0]
    charges = [0]*n
    paid = [0]+[C[i]-v[i] for i in range(1, n)]
    increase = [0]*n
    gain = 0
    for L in range(t+a+1, r+1):
        i = next(k for k, h in enumerate(H) if h >= L)
        assert i > 0
        if i in flipped:
            assert L+z[i] <= m or L <= t+best[i]
        for k in Q[i][1]:
            increase[k] += 1
        gain += best[i]
        charges[i] += max(0, L-t-best[i])
        stats['layers'] += 1
    if a == 2:
        stats['last5'] += 1
        for i in range(1, n):
            if i in flipped:
                assert charges[i] <= 1
                continue
            c = max(0, H[i]-t-best[i])
            assert c <= min(3, paid[i])
            if c and best[i] < 6:
                assert best[i+1] >= best[i]+c+1
            if c == 3:
                stats['triple'] += 1
                assert beta[i] == t+2
                assert any(paid[j] >= 2 for j in range(i+1, n))
    extra = {2: 2, 3: 2, 4: 1, 5: -1}[a]
    assert sum(charges) <= sum(paid)+extra
    assert R(A[0], D[0], C[0]) >= tri(a)+v[0]+extra
    assert tri(r-t) <= tri(a)+gain+sum(charges)
    D2 = [x+y for x, y in zip(D, increase)]
    C2 = [x+y for x, y in zip(C, increase)]
    assert solve(F, A, D2, C2)[0] == r
    area = sum(R(x, y, c) for x, y, c in zip(A, D2, C2))
    assert area == R(a, D[0], C[0])+sum(v[1:])+sum(paid)+gain <= tri(r)
    stats['payment'] += 1


def test(s, p, F, t, stats):
    keep = [i for i, x in enumerate(s) if u(x, p[i], t)]
    if not keep:
        return
    s, p, F = restrict(s, p, F, keep)
    m = t+7
    n = len(s)
    r, beta, gamma = measure(s, F)
    _, P, Q = measure([x+1 for x in s], F)
    assert r <= m and all(max(s[i]-1, P[i]-1) <= p[i] < m and
                          s[i]+max(0, Q[i]-1) <= m for i in range(n))
    G = tuple(((1 << n)-(2 << i)) ^ f for i, f in enumerate(F))
    z = [max(0, y+1-t) for y in p]
    v = [x-y for x, y in zip(s, z)]
    w = sum(z[i]+max(0, tri(s[i]-1)-tri(beta[i])) for i in range(1, n))
    caps = sorted([(m-beta[0], G[0]), (m-gamma[0], F[0])])
    (a, _), (b, _) = caps
    assert min(v) >= 1 and a+b >= 8+v[0]
    assert R(a, b, m)+sum(v[1:])+w <= tri(m) and sum(v)+28 <= tri(m)
    stats['words'] += 1
    if a >= 5 and R(a, b, m)+w >= 28+v[0]:
        stats['large'] += 1
        return
    if a == b == 5 and v[0] == 1:
        assert w == sum(z[1:]) == 3 and max(z[1:]) >= 2
        h = next(i for i in range(1, n) if z[i] >= 2)
        if (h == 1) == bool(caps[0][1] & 2):
            caps.reverse()
        stats['equal'] += 1
        payment(s, z, beta, F, t, caps, stats, True)
        return
    if a >= 2 and a+b >= 9+v[0]:
        payment(s, z, beta, F, t, caps, stats)
        return
    assert a <= 5
    endings = []
    for side, (x, mask) in enumerate(caps):
        if x >= 7:
            endings.append(set())
            continue
        assert (P[0] if mask == G[0] else Q[0]) == m-x+1
        ends = set()
        for path in paths(F, G, mask):
            L = sum(1 if d == 1 else s[k] for k, d in path)
            if L == m-x:
                assert all(d == 1 for _, d in path[:-1])
                ends.add(path[-1][0])
        assert ends
        q = {1: 4, 2: 3}.get(a, 2)
        endings.append(ends if all(z[i] >= q for i in ends) else set())
    if not any(endings):
        assert R(a, b, m)+w >= 28+v[0]
        stats['direct'] += 1
        return
    changed = sorted((x+int(bool(ends)), mask)
                     for (x, mask), ends in zip(caps, endings))
    stats['raised'] += 1
    if changed[0][0] >= 5:
        cut = endings[0] | endings[1]
        shorter = [y-(i in cut) for i, y in enumerate(s)]
        _, B2, C2 = measure(shorter, F)
        assert R(m-C2[0], m-B2[0], m)+sum(shorter[1:])-sum(v[1:]) >= 28+v[0]
        stats['large_after'] += 1
    else:
        payment(s, z, beta, F, t, changed, stats)


def word(w, values, stats):
    s = tuple(map(abs, values))
    F = data(w, values)
    _, B, C = measure([x+1 for x in s], F)
    p = tuple(max(x-1, b-1) for x, b in zip(s, B))
    m = max(12, max(p)+1, max(x+max(0, c-1) for x, c in zip(s, C)))
    test(s, p, F, m-7, stats)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Do not use -O")
    stats = Counter()
    for n in range(1, 5):
        for a in permutations(range(2, n+1)):
            for d in product((1, -1), repeat=n-1):
                w = (1,)+tuple(i*j for i, j in zip(a, d))
                for signs in product((1, -2, 4, -6, 9, -11), repeat=n):
                    word(w, signs, stats)
    print("small", dict(stats))
    stats = Counter()
    rng = Random(900172)
    for _ in range(12000):
        n = rng.randint(3, 11)
        w = tuple(i*rng.choice((1, -1)) for i in rng.sample(range(1, n+1), n))
        values = tuple(rng.randint(1, 13)*rng.choice((1, -1)) for _ in w)
        word(w, values, stats)
    print("random", dict(stats))
    stats = Counter()
    for t in range(5, 9):
        # Root budgets (5,5), with a preceding block before h, then without.
        signs = [4, 2, 1]+[-3, -2]+[-1]*t+[1]*t
        w = [1]+list(range(-4, -t-6, -1))+[3, 2]+list(range(2*t+5, t+5, -1))
        word(tuple(w), tuple(signs), stats)
        signs = [4]+[-3, -2]+[-1]*t+[2, 1]+[1]*t
        w = [1]+list(range(-2, -t-4, -1))+[t+5, t+4]+list(range(2*t+5, t+5, -1))
        word(tuple(w), tuple(signs), stats)
    assert stats['equal'] == 8
    print("two choices at (5,5)", dict(stats))
