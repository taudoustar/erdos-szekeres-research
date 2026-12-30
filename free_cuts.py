"""Extension in 嵌套分割与偶子集.md, Sections 8 and 9.

Requires only Python 3.10+ and the scripts in this folder.
"""
from argparse import ArgumentParser
from functools import lru_cache
from itertools import combinations, permutations, product
from random import Random

from nested_cuts import (axes, side, minimize, H, E, value, overlap, split,
                         circular, family)


def cutoff(l, U):
    return min([l]+[x+y for x, y in U])


def opt(m, l, U):
    return max((value(m, U, a), a) for a in range(cutoff(l, U)+1))


def opposite(m, l, U, s):
    p, q = U[-1]
    assert s >= 1 and s+q <= l and p < l
    assert all(x <= p and y >= q for x, y in U)
    if s > p+1:
        A = U
        for x in range(p, s):
            A = opposite(m, l, A, x+1)
        assert A == ((s, q),)
        return A
    A = tuple((max(x, s-1), y) for x, y in U)
    old, a = opt(m, l, A)
    assert a >= max(s-1, q)
    B = tuple((x+1, y) for x, y in A)
    assert min(l, a+1) <= cutoff(l, B)
    if p < a < l and s+q > a+1:
        assert a+1 <= cutoff(l, A)
        overlap(m, l, A, s, old, a)
    assert value(m, B, min(l, a+1)) >= old + E(m, s, p)
    return minimize(B)


def explicit(m, a, U, s, b):
    # Here U already has the coordinates (x>=p, y<=q).
    p, q = U[0]
    X = set(range(a+1))
    V = set(range(b+1))
    def front(t):
        return set(range(min(t, a)+1))
    def back(t):
        return set(range(max(0, a-t), a+1))
    extra = V-X
    assert len(extra) <= s
    A = extra | set(sorted(X-back(q))[:s-len(extra)])
    assert len(A) == s and A.isdisjoint(back(q))
    Z = A | {a}
    assert Z-back(q) == A and Z-front(p)
    # Extend each old left end past a, if it was clipped.
    pairs = [(set(range(min(x, b)+1)), back(y) | A) for x, y in U]
    canonical = [(set(range(min(x, b)+1)), set(range(max(0, b-y-s), b+1)))
                 for x, y in U]
    for (P, Q), (P0, Q0) in zip(pairs, canonical):
        assert P | Q == V and len(P) == len(P0) and len(Q) == len(Q0)
    old = [(front(x), back(y)) for x, y in U]
    count = count0 = added = 0
    for k in range(1, (m+1)//2+1):
        for z in combinations(range(m+1), 2*k):
            S = set(z)
            def good(test):
                return all(max(len(S & P), len(S & Q)) > k for P, Q in test)
            reached = good(pairs)
            count += reached
            count0 += good(canonical)
            assert not good(old) or reached
            if len(S & Z) > k and len(S & front(p)) <= k:
                assert reached and not good(old)
                added += 1
    assert added >= E(m, s, p) and count == count0


def same(m, l, U, s, check=False):
    # The first coordinate has the rank on the preferred side.
    q, p = U[-1]
    assert s >= 1 and s+q <= l and p < l
    assert all(y >= p and x <= q for x, y in U)
    U = tuple((y, x) for x, y in reversed(U))
    old, a = opt(m, l, U)
    assert a >= p
    b = min(a+s, l)
    W = tuple((x, y+s) for x, y in U)
    assert b <= cutoff(l, W)
    if check:
        explicit(m, a, U, s, b)
    assert value(m, W, b) >= old + E(m, s, p)
    return minimize((y, x) for x, y in W)


def semicircle(q, j):
    return any(all(side(q, i, k) > 0 for k in range(j, len(q)) if k != i)
               for i in range(j, len(q)))


def choice(w, signed):
    n = len(w)
    q = axes(w)
    mask = (1 << n)-1
    F = [sum(1 << j for j in range(i+1, n) if signed[i]*side(q, i, j) > 0)
         for i in range(n)]
    d = next(j for j in range(n) if semicircle(q, j))
    cuts = []
    for i in range(d):
        later = mask ^ ((2 << i)-1)
        needed = 0
        for h in range(i):
            side_i = F[h] if (F[h] >> i) & 1 else ~F[h]
            needed |= later & side_i
        if needed & F[i] and needed & ~F[i]:
            assert d >= 3
            return None
        lengthen = bool(needed & F[i])
        near = F[i] if lengthen else later ^ F[i]
        c = (F[0] >> i) & 1
        x = near if not c else later ^ near
        cuts.append((x, later ^ x, c, lengthen))
    return d, F, cuts


def verify(w, signed, e=0):
    a = choice(w, signed)
    if a is None:
        return None
    d, F, cuts = a
    n = len(w)
    @lru_cache(None)
    def rank(A):
        if not A:
            return 0
        t = A & -A
        i = t.bit_length()-1
        rest = A ^ t
        return max(rank(rest), abs(signed[i])+rank(rest & F[i]),
                   1+rank(rest & ~F[i]))
    mask = (1 << n)-1
    l, beta, gamma = circular(w, signed)
    assert l == rank(mask)
    m = l+e
    costs = [E(m, abs(s), p) for s, p in zip(signed, beta)]

    def profile(b):
        suffix = mask ^ ((1 << b)-1)
        assert rank(suffix) <= l
        return [(rank(x & suffix), rank(y & suffix)) for x, y, _, _ in cuts[:b]]

    u = profile(d)
    tail = sum(costs[d:])
    t = rank(mask ^ ((1 << d)-1))
    assert t <= cutoff(l, u) and tail <= value(m, minimize(u), t)
    for i in reversed(range(d)):
        _, _, c, lengthen = cuts[i]
        u = [(y, x) for x, y in u] if c else u
        u = tuple(sorted(u, key=lambda z: (z[0], -z[1])))
        p = (beta[i], gamma[i])
        assert u[-1] == (p[::-1] if lengthen else p)
        A = opt(m, l, minimize(u))[0]
        assert A >= tail
        B = (same if lengthen else opposite)(m, l, u, abs(signed[i]))
        assert opt(m, l, B)[0] >= A+costs[i]
        u = profile(i)
        assert opt(m, l, minimize(u))[0] >= opt(m, l, B)[0]
        tail += costs[i]
    assert tail <= H(m, l)
    return l, tail, d


def second_family(m):
    assert m >= 4
    return ((1,)+tuple(range(-3, -m-1, -1))+(m+1, 2, -m-2),
            (-1, 2-m)+tuple(range(1-m, 0))+(1,))


def tests():
    from circle_blocks import verify as integer_check
    from convex_check import hull
    c = e = 0
    for l in range(1, 8):
        for m in (l, l+2):
            for h in range(1, l+2):
                for a in combinations(range(l+1), h):
                    for b in combinations(range(l+1), h):
                        U = tuple(zip(a, reversed(b)))
                        old = opt(m, l, U)[0]
                        x, y = U[-1]
                        if x < l:
                            for s in range(1, l-y+1):
                                W = opposite(m, l, U, s)
                                assert opt(m, l, W)[0] >= old + E(m, s, x)
                                c += 1
                        if y < l:
                            for s in range(1, l-x+1):
                                W = same(m, l, U, s, check=(l <= 4))
                                assert opt(m, l, W)[0] >= old + E(m, s, y)
                                c += 1
                                e += l <= 4
            value.cache_clear()
    print('steps', c, 'including explicit subset comparisons', e)

    for n in range(2, 8):
        stats = [0]*(n-1)
        uncovered = 0
        for p in permutations(range(2, n+1)):
            for z in product((-1, 1), repeat=n-1):
                w = (1,)+tuple(x*y for x, y in zip(p, z))
                a = choice(w, (1,)*n)
                if a is None:
                    assert n >= 5
                    uncovered += 1
                else:
                    stats[a[0]] += 1
        print('directions', n, 'minimal prefix counts', stats, 'uncovered', uncovered)

    rng = Random(765145)
    tested = new = 0
    for i in range(8000):
        n = rng.randint(3, 11)
        w = tuple(v*rng.choice((-1, 1)) for v in rng.sample(range(1, n+1), n))
        signed = tuple(rng.choice((-3, -2, -1, 1, 2, 3)) for _ in w)
        if verify(w, signed, i % 3):
            tested += 1
            new += split(w, signed) is None
    print('random words verified', tested, 'newly covered', new)
    for m in range(4, 15):
        w, s = family(m)
        assert verify(w, s) == (m, 2**m-1, 3)
        w, s = second_family(m)
        assert verify(w, s) == (m, 2**m-1, m) and split(w, s) is None
        if m <= 7:
            points, k = integer_check(w, s, m)
            assert len(points) == 2**m and k == m+1 and (0, 0) not in hull(points)
    print('two equality families for 4..14, second integer family for 4..7')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('assertions are required')
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--test', action='store_true')
    if parser.parse_args().test:
        tests()
    w = (1, -3, -2, 4, -5)
    assert choice(w, (1,)*5) is None
    print('example outside the criterion', w)
