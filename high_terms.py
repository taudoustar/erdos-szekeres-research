"""Exact checks for 任意方向的高次项.md. Python 3.10+, standard library.

--proof     self-contained finite part of the proof, 4 <= N <= 10
--test      separate tests using other modules in the same directory
--save CSV  with --test, export the 64-point equality example
"""
from argparse import ArgumentParser
from collections import Counter
from csv import writer
from functools import lru_cache
from itertools import permutations, product
from math import comb
from random import Random


def red(pairs):
    """Keep minimal pairs for the product order."""
    result = []
    for x, y in sorted(pairs):
        if not result or y < result[-1][1]:
            result.append((x, y))
    return tuple(result)


def flip(U):
    return tuple((y, x) for x, y in reversed(U))


def check(n, full=False):
    # Compute all required maxima at once. With full=True also run the
    # parameters already covered by the large-t lemma.
    ts = range(1, n if full else n//2)
    zero = (0,)*len(ts)
    bound = tuple((n-t)*(n-t+1) for t in ts)
    count = [0, 0]

    @lru_cache(None)
    def costs(s, p):
        return tuple(s*(p < n-t) + max(0, s-t) for t in ts)

    def save(table, U, value):
        U = min(U, flip(U))
        if U in table:
            value = tuple(map(max, table[U], value))
        table[U] = value

    def push(U, value):
        save(buckets[U[0][0]+U[-1][1]], U, value)

    def shift(U, s):
        return tuple((max(x+1, s), y) for x, y in U)

    # A normalized G suffix of rank h consists of h blocks. Its first
    # direction is one of the two ends of its angular order.
    tails = {((0, 0),): zero}
    buckets = [{} for _ in range(2*n+1)]
    for h in range(1, n+1):
        more = {}
        for U, value in tails.items():
            for L in {U, flip(U)}:
                for s in range(1, h+1):
                    v = tuple(map(int.__add__, value, costs(s, h-1)))
                    V = red(shift(L, s)+((0, h),))
                    save(more, V, v)
                    count[0] += 1
        tails = more
        for U, v in tails.items():
            push(U, v)

    # Prepend an active block. A partial list of cuts is enough. At
    # (p,q) keep the initial segment through this pair. The lower
    # estimate max(p,s-1) on the true budget gives an upper reward.
    best = zero
    for g, table in enumerate(buckets):
        for U, value in table.items():
            best = tuple(map(max, best, value))
            for L in {U, flip(U)}:
                for j, (p, q) in enumerate(L):
                    if p >= n:
                        continue
                    for s in range(1, n-q+1):
                        W = red(shift(L[:j+1], s))
                        v = tuple(map(int.__add__, value, costs(s, max(p, s-1))))
                        if W[0][0]+W[-1][1] <= g:
                            raise ArithmeticError("level must increase")
                        push(W, v)
                        count[1] += 1
    print(n, sum(map(len, buckets)), *count, best, flush=True)
    if best != bound:
        raise ArithmeticError((n, best, bound))
    return best


def prove():
    print("N states tail_steps active_steps maxima")
    for n in range(4, 11):
        check(n)


def lower(m, s, p, pref, a):
    """Trim by a, using the supplied p values before trimming."""
    keep = [i for i, (x, y) in enumerate(zip(s, p)) if x > a and y < m-a]
    F = tuple(sum(1 << j for j, z in enumerate(keep) if pref[i] >> z & 1)
              for i in keep)
    return (m-2*a, tuple(s[i]-a for i in keep),
            tuple(p[i]-a for i in keep), F)


def valid(m, s, p, pref, strong):
    from turn_strips import measure
    l, b, g = measure(s, pref)
    assert l <= m
    assert all(max(x-1, y) <= z < m for x, y, z in zip(s, b, p))
    if strong:
        for j, z in enumerate(pref):
            for u in pref[:j]:
                assert (u & z) == (0 if u >> j & 1 else z)


def pack(n, s, p, pref, z):
    """Check disjointness and coordinate improvement at an active tight block."""
    X = [i for i in range(z) if not (pref[i] >> z & 1)]
    Y = [i for i in range(z) if pref[i] >> z & 1]
    Y += [i for i in range(z+1, len(s)) if pref[z] >> i & 1]
    Z = [z] + [i for i in range(z+1, len(s)) if not (pref[z] >> i & 1)]
    used = set()
    for clique, transpose in ((Z, False), (X+[z], False), (Y, True)):
        q = 0
        seen = 0
        for i in reversed(clique):
            assert not (pref[i] & seen)
            seen |= 1 << i
            q = max(q+1, s[i])
            assert q <= p[i]+1
            if i == z and clique is not Z:
                continue
            for j in range(s[i]):
                x, y = (j, n-q) if transpose else (n-q, j)
                assert x+y < n and (x, y) not in used
                used.add((x, y))
    assert len(used) == sum(s)


def paired(n, s, p, t):
    u = n-t
    return sum(x*(y < u)+max(0, x-t) for x, y in zip(s, p))


def check_group(n, s, p, pref, k, a, stats):
    valid(n, s, p, pref, True)
    stats["groups"] += 1
    pivots = [i for i in range(len(s)) if s[i] == p[i]+1 and pref[i]]
    for z in pivots:
        pack(n, s, p, pref, z)
        stats["pivots"] += 1
    simple = not any(pref)
    if not pivots and not simple and n >= 11:
        stats["compensation"] += 1
        assert paired(n, s, p, n-1) <= 1
    assert sum(s) <= n*(n+1)//2
    value = comb(a+k-2, k-2)*sum(s)
    bound = comb(a+k-2, k-2)*(n*(n+1)//2)
    for t in range(1, n):
        u = n-t
        cost = paired(n, s, p, t)
        if n <= 10 or simple or pivots or t >= u-1:
            assert cost <= u*(u+1)
        assert 2*cost <= 3*u*(u+1)
        value += comb(a+t+k-2, k-2)*cost
        bound += comb(a+t+k-2, k-2)*u*(u+1)
    assert value <= bound
    if not pivots and not simple and n >= 11:
        assert value < bound
    return value, bound


def check_word(w, v, extra, stats, sharp=False):
    from circle_cap import data, short
    from interval_wedge import J
    from turn_strips import measure
    s = tuple(map(abs, v))
    f = data(w, v)
    l, b, _ = measure(s, f)
    m = l+extra
    tags = [(i, x) for i, y in enumerate(s)
            for x in range(y, min(y, b[i]+1)-1, -1)]
    ss = tuple(x for _, x in tags)
    ff = tuple(sum(1 << j for j, (u, _) in enumerate(tags) if f[i] >> u & 1)
               for i, _ in tags)
    ll, pp, _ = measure(ss, ff)
    assert l == ll
    stats["words"] += 1
    stats["split"] += len(ss) != len(s)
    for k in range(1, (m+1)//2+1):
        if k > 1 and 3*k <= m and not sharp:
            continue
        actual = sum(J(m, k, x, y) for x, y in zip(s, b))
        target = comb(m+1, 2*k)
        assert actual == sum(comb(x, k)*comb(m-y-1, k-1) for x, y in zip(ss, pp))
        assert actual <= target
        if sharp:
            assert actual == target
        if k == 1 or 3*k <= m:
            continue
        stats["terms"] += 1
        pos = sorted({i for (i, x), p in zip(tags, pp) if x >= k and p <= m-k})
        stats["outside"] += not short(w, pos)
        if sharp and 2*k <= m and k == len(v)-m:
            assert not short(w, pos)
        M, x, y, F = lower(m, ss, pp, ff, k-1)
        value = cap = 0
        for a in range((M+1)//2):
            z, Z = check_group(*lower(M, x, y, F, a), k, a, stats)
            value += comb(a+k-2, k-2)*z
            cap += comb(a+k-2, k-2)*Z
        assert (value, cap) == (actual, target)


def family(m, r):
    assert 0 < r < m
    w = tuple(-i if r < i <= 2*r else i for i in range(1, m+r+1))
    v = (r-m,)*r + tuple(range(-r, 0)) + tuple(range(r-m, 0))
    return w, v


def tests(save=None):
    from circle_blocks import verify
    from convex_check import hull
    def batch(stream, sharp=False):
        stats = Counter()
        for w, v, extra in stream:
            check_word(w, v, extra, stats, sharp)
        print(dict(stats), flush=True)

    batch(((1,)+tuple(x*y for x, y in zip(perm, signs)), v, 0)
          for n in range(1, 5) for perm in permutations(range(2, n+1))
          for signs in product((1, -1), repeat=n-1)
          for v in product((1, -1, 2, -2), repeat=n))
    rng = Random(262912)
    def random_words():
        for _ in range(1200):
            n = rng.randint(3, 11)
            w = tuple(x*rng.choice((-1, 1)) for x in rng.sample(range(1, n+1), n))
            v = tuple(rng.randint(1, 6)*rng.choice((-1, 1)) for _ in w)
            yield w, v, rng.randrange(3)
    batch(random_words())
    batch(((*family(m, r), 0) for m in range(2, 21) for r in range(1, m)), True)
    # A long, non-tight word surrounding the origin.
    stats = Counter()
    for N in range(11, 33):
        # Zeros are not used. Two intersecting F and G sides have ranks
        # well below N. The p's here are deliberately loose upper bounds.
        check_group(N, (2, 2, 2), (N-1, N-1, N-1), (2, 4, 0), N-1, 0, stats)
    print("additional large groups", dict(stats), flush=True)
    points, h = verify(*family(6, 3), 6)
    assert len(points) == 64 and h == 7 and (0, 0) not in hull(points)
    print("example", len(points), "hull", len(hull(points)), "maximum", h)
    if save:
        with open(save, "w", encoding="utf-8", newline="") as out:
            csv = writer(out)
            csv.writerow(("x", "y"))
            csv.writerows(points)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--proof", action="store_true")
    parser.add_argument("--test", action="store_true")
    parser.add_argument("--save")
    args = parser.parse_args()
    if args.save and not args.test:
        parser.error("--save requires --test")
    if not args.proof and not args.test:
        parser.print_help()
    if args.proof:
        prove()
    if args.test:
        tests(args.save)


if __name__ == "__main__":
    main()
