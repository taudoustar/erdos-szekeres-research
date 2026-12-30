"""Two increasing families of initial and final segments in 嵌套分割与偶子集.md.

Run python -B nested_cuts.py --test.  Python 3.10+, standard library.
All lengths use vertex counts and all bit indices start at 0.
"""
from argparse import ArgumentParser
from functools import lru_cache
from itertools import combinations, product, permutations
from math import comb
from random import Random

from circle_blocks import axes, side, circular
from rotation_balls import C


def H(m, a):
    return sum(comb(m, j) for j in range(a))


def E(m, s, p):
    return C(m, s-1, m-p)


def minimize(pairs):
    ans = []
    for x, y in sorted(set(pairs)):
        if not ans or y < ans[-1][1]:
            ans.append((x, y))
    return tuple(ans)


def swap(pairs):
    return tuple((y, x) for x, y in reversed(pairs))


def hit(S, a, pairs):
    k = S.bit_count()//2
    if (S & ((1 << (a+1))-1)).bit_count() <= k:
        return False
    for x, y in pairs:
        ix = (1 << (min(x, a)+1))-1
        iy = ((1 << (min(y, a)+1))-1) << max(0, a-y)
        if (S & ix).bit_count() <= k and (S & iy).bit_count() <= k:
            return False
    return True


def brute(m, pairs, a):
    return sum(hit(S, a, pairs) for S in range(1 << (m+1))
               if S.bit_count() % 2 == 0)


@lru_cache(None)
def both(m, a, x, y):
    # Count even subsets with a strict majority at both ends.
    u = min(x, a)+1
    v = min(y, a)+1
    z = max(0, u+v-a-1)
    if z < 2:
        return 0
    result = 0
    for i in range(2, z+1):
        for j in range(u-z+1):
            for h in range(v-z+1):
                # Outside both ends select e items. Each strict majority
                # requires i-e>|j-h| with i+e+j+h even.
                limit = min(m+1-u-v+z, i-abs(j-h)-1)
                for e in range((i+j+h) % 2, limit+1, 2):
                    result += (comb(z, i)*comb(u-z, j)*comb(v-z, h)
                               * comb(m+1-u-v+z, e))
    return result


@lru_cache(None)
def value(m, pairs, a):
    if not pairs:
        return H(m, a)
    # When the first test at the right end fails at j, the left test
    # at j must succeed. Adjacent overlaps give the following difference.
    u = H(m, min(pairs[0][0], a)) + H(m, min(pairs[-1][1], a))
    for i, (x, y) in enumerate(pairs):
        u -= both(m, a, x, y)
        if i:
            u += both(m, a, x, pairs[i-1][1])
    return u


def opt(m, l, pairs):
    return max((value(m, pairs, a), a) for a in range(l+1))


def increment(m, a, p, i):
    """Contribution G_i and L_i with n=a-p, c=p-i, d=m-a."""
    n, c, d = a-p, p-i, m-a
    assert min(n, d) > 0 and min(c, i) >= 0
    return (comb(n+i-1, i)*comb(d+c, d),
            comb(n+i, i)*comb(d+c-1, d-1))


def overlap(m, l, pairs, s, old, a):
    # In this branch, the first s places and last q+1 places
    # intersect in at least two places.
    p, q = pairs[-1]
    h = a-q
    assert p < a < l and 0 <= h <= s-2
    gs = ls = gb = lb = 0
    d, n = m-a, a-p
    base = []
    for i in range(s):
        # Independent lower bounds on n and c.
        c = s-i-1
        b = comb(n+i-1, i)*comb(d+c, d)
        t = comb(n+i, i)*comb(d+c-1, d-1)
        base.append((b, t))
        if i <= h:
            x = next(x for x, y in pairs if y <= a-i)
            g, loss = increment(m, a, x, i)
            assert g >= b and loss*b <= t*g
            gs += g
            ls += loss
            gb += b
            lb += t
    assert all(b1*t2 >= t1*b2 for (b1, t1), (b2, t2) in zip(base, base[1:]))
    target = E(m, s, p)
    assert sum(b for b, t in base) == sum(t for b, t in base) == target
    shifted = tuple((x+1, y) for x, y in pairs)
    v = value(m, shifted, a+1)
    assert gs == v-old and ls == v-value(m, pairs, a+1)
    assert ls >= gs
    b, t = base[h]
    assert (ls-lb)*b <= t*(gs-gb)
    assert (target-lb)*b >= t*(target-gb)
    assert t > b and gs >= target


def step(m, l, pairs, s, check=False):
    """Apply the lemma to a collection ending in its selected cut."""
    p, q = pairs[-1]
    assert all(x <= p and y >= q for x, y in pairs)
    assert p < l and s+q <= l and s > 0
    if s > p+1:
        assert E(m, s, p) == sum(E(m, x+1, x) for x in range(p, s))
        U = pairs
        for x in range(p, s):
            U, _ = step(m, l, U, x+1, check)
        assert U == ((s, q),)
        return U, 4
    # Do not delete ties here. This keeps (p,q) even if redundant.
    A = tuple(sorted(((max(s-1, x), y) for x, y in pairs),
                     key=lambda v: (v[0], -v[1])))
    old, a = opt(m, l, A)
    assert a >= max(s-1, q)
    B = tuple((x+1, y) for x, y in A)
    if a == l:
        branch = 0
    elif a <= p:
        branch = 1
    elif s+q <= a+1:
        branch = 2
    else:
        branch = 3
        if check:
            overlap(m, l, A, s, old, a)
    assert value(m, B, min(l, a+1)) >= old + E(m, s, p)
    return minimize(B), branch


def split(w, signed):
    """Find a prefix with the separation property and a semicircle suffix."""
    n = len(w)
    q = axes(w)
    mask = (1 << n)-1
    F = [sum(1 << j for j in range(i+1, n) if signed[i]*side(q, i, j) > 0)
         for i in range(n)]
    d = 0
    while d < n and F[d]:
        if any(any((F[h] >> d ^ F[h] >> j) & 1 == 0
                   for j in range(d+1, n) if (F[d] >> j) & 1)
               for h in range(d)):
            break
        d += 1
    if not any(all(side(q, i, j) > 0 for j in range(d, n) if j != i)
               for i in range(d, n)):
        return None
    Y = F[0] if d else 0
    cuts = []
    for i in range(d):
        later = mask ^ ((2 << i)-1)
        c = (Y >> i) & 1
        x = F[i] if c else later ^ F[i]
        cuts.append((x, later ^ x, c))
    return d, F, cuts


def verify_word(w, signed, e=0):
    z = split(w, signed)
    if z is None:
        return None
    d, F, cuts = z
    n = len(w)
    sizes = tuple(map(abs, signed))
    @lru_cache(None)
    def rank(A):
        if not A:
            return 0
        t = A & -A
        i = t.bit_length()-1
        rest = A ^ t
        return max(rank(rest), sizes[i]+rank(rest & F[i]),
                   1+rank(rest & ~F[i]))

    mask = (1 << n)-1
    l, beta, gamma = circular(w, signed, slow=(n <= 7))
    assert l == rank(mask)
    m = l+e
    costs = [E(m, s, p) for s, p in zip(sizes, beta)]

    def profile(b):
        suffix = mask ^ ((1 << b)-1)
        return [(rank(x & suffix), rank(y & suffix)) for x, y, _ in cuts[:b]]

    u = profile(d)
    tail_cost = sum(costs[d:])
    tail_h = rank(mask ^ ((1 << d)-1))
    assert tail_cost <= value(m, minimize(u), tail_h)
    for i in reversed(range(d)):
        v = u
        if cuts[i][2]:
            v = [(y, x) for x, y in v]
        assert v[-1] == (beta[i], gamma[i])
        v = tuple(sorted(v, key=lambda z: (z[0], -z[1])))
        assert v[-1] == (beta[i], gamma[i])
        a = opt(m, l, minimize(v))[0]
        assert a >= tail_cost
        B, _ = step(m, l, v, sizes[i], True)
        u = profile(i)
        if cuts[i][2]:
            B = swap(B)
        assert opt(m, l, minimize(u))[0] >= opt(m, l, B)[0] >= a + costs[i]
        tail_cost += costs[i]
    assert tail_cost <= H(m, l)
    return l, tail_cost, d


def family(m):
    assert m >= 4
    return ((-1, 3, -4, 5, -2)+tuple(range(6, m+3)),
            (m-2, 1, 1-m, -1)+tuple(range(2-m, 0)))


def by_k(m, U, a, k):
    return sum(hit(sum(1 << i for i in S), a, U)
               for S in combinations(range(m+1), 2*k))


def tests():
    from circle_blocks import verify
    from convex_check import hull
    old = new = small = 0
    for m in range(1, 9):
        counts = [0]*5
        for h in range(1, m+2):
            for X in combinations(range(m+1), h):
                for Y in combinations(range(m+1), h):
                    U = tuple(zip(X, reversed(Y)))
                    old += 1
                    if m <= 5:
                        for a in range(m+1):
                            assert value(m, U, a) == brute(m, U, a)
                            small += 1
                    p, q = U[-1]
                    if p == m:
                        continue
                    for s in range(1, m-q+1):
                        B, j = step(m, m, U, s, True)
                        counts[j] += 1
                        assert opt(m, m, B)[0] >= opt(m, m, U)[0]+E(m, s, p)
        new += sum(counts)
        value.cache_clear()
    print('antichains', old, 'steps', new, 'explicit subset counts', small)

    rng = Random(72318)
    counts = [0]*5
    for it in range(2000):
        m = rng.randint(4, 30)
        l = rng.randint(4, m)
        p, q = rng.randrange(l), rng.randrange(l)
        s = rng.randint(1, min(p+1, l-q))
        h = rng.randint(0, min(p, l-q, 6))
        U = tuple(zip(sorted(rng.sample(range(p), h))+[p],
                      sorted(rng.sample(range(q+1, l+1), h), reverse=True)+[q]))
        _, j = step(m, l, U, s, True)
        counts[j] += 1
    assert counts[3] > 0
    print('extra steps, by branch', counts)
    value.cache_clear()

    def sem(q, j):
        return any(all(side(q, i, k) > 0 for k in range(j, len(q)) if k != i)
                   for i in range(j, len(q)))

    def classify(w, s):
        z = verify_word(w, s)
        if z is None:
            return 0
        assert verify_word(w, s, 2)
        q = axes(w)
        return 1 if sem(q, 0) else 2 if sem(q, 1) else 3

    counts = [0]*4
    for n in range(1, 5):
        for v in permutations(range(1, n+1)):
            for sign in product((-1, 1), repeat=n-1):
                w = tuple(x*y for x, y in zip(v, (1,)+sign))
                for s in product((-2, -1, 1, 2), repeat=n):
                    counts[classify(w, s)] += 1
    print('words through four blocks, by category', counts)
    rng = Random(42173)
    counts = [0]*4
    for _ in range(2000):
        n = rng.randint(5, 10)
        w = tuple(j*rng.choice((-1, 1)) for j in rng.sample(range(1, n+1), n))
        s = tuple(rng.choice((-3, -2, -1, 1, 2, 3)) for _ in w)
        counts[classify(w, s)] += 1
    print('longer words, by category', counts)
    for m in range(4, 21):
        w, s = family(m)
        assert verify_word(w, s) == (m, 2**m-1, 3)
        assert not sem(axes(w), 1)
        if m <= 7:
            points, k = verify(w, s, m)
            assert len(points) == 2**m and k == m+1 and (0, 0) not in hull(points)
    print('sharp parameters 4..20 and integer coordinates for 4..7')

    # The maximum over a cannot be taken separately for each k in the proof.
    m, k = 20, 2
    U, V = ((3, 6), (5, 5)), ((4, 6), (6, 5))
    b, c = [max(by_k(m, Q, a, k) for a in range(m+1)) for Q in (U, V)]
    assert (b, c) == (455, 538) and c-b < comb(4, k)*comb(14, k-1)
    print('fixed-k obstruction:', b, c, 'gain', c-b, 'required', 84)


def main():
    if not __debug__:
        raise RuntimeError('assertions are required')
    from circle_blocks import verify
    from convex_check import hull
    from csv import writer
    p = ArgumentParser(description=__doc__)
    p.add_argument('--test', action='store_true')
    p.add_argument('--save')
    args = p.parse_args()
    if args.test:
        tests()
    w, s = family(6)
    points, k = verify(w, s, 6)
    print('word', w, 'lengths', s)
    print('size', len(points), 'largest convex subset', k, 'hull', len(hull(points)))
    if args.save:
        with open(args.save, 'w', newline='', encoding='utf-8') as f:
            out = writer(f, lineterminator='\n')
            out.writerow(('x', 'y'))
            out.writerows(points)


if __name__ == '__main__':
    main()
