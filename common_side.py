"""Directional trimming, half turns and the binomial bounds in 共同方向与逆序删列.md.

Python 3.10+. Run with assertions enabled, from the directory of the notes.
The reference ray is the cut immediately before the first entry of w.
"""
from collections import Counter
from functools import lru_cache
from itertools import permutations, product
from math import comb
from random import Random

from circle_cap import data
from interval_wedge import F, J
from semicircle import rect, tails
from turn_strips import measure


def up(a):
    return len(tails(a))


def down(a):
    return up(-x for x in a)


def rank(a):
    """Maximum over all angular cuts. Labels need not be consecutive."""
    if not a:
        return 0
    n = len(a)
    b = (a + [-x for x in a])*2
    return max(up(b[i:i+n]) for i in range(2*n))


def unpack(w, sizes, near):
    # An entry -i is in the first half of actual directions, +i in the other.
    blocks = [None]*len(w)
    first = 1
    for i, s in enumerate(sizes):
        blocks[i] = range(first, first+s)
        first += s
    result, owner = [], {}
    for u in w:
        i = abs(u)-1
        a = [j if u < 0 else -j for j in blocks[i]]
        result.extend(sorted(a, reverse=not near[i]))
        owner.update((j, i) for j in a)
    return result, owner


def columns(a, stats):
    """In the reference window N precedes P. Along the actual arc P precedes N."""
    left = [x for x in a if x < 0]
    right = [x for x in a if x > 0]
    assert right + left == a
    groups = []
    for arc in left, right[::-1]:
        depth = {}
        for x in arc:
            depth[x] = 1+max((d for y, d in depth.items() if abs(y) < abs(x)), default=0)
        for d in range(1, max(depth.values(), default=0)+1):
            groups.append([x for x in arc if depth[x] == d])
    groups.sort(key=lambda g: min(map(abs, g)))
    assert len(groups) == down(a)
    r = rank(a)
    for k, g in enumerate(groups):
        assert k+len(g) <= r
        stats["columns"] += 1
    if left and right:
        stats["mixed arcs"] += 1
    return groups


def trim(w, sizes, near, pref, r, beta, gamma, p, t, stats):
    v = [max(0, s-max(0, b+1-t)) for s, b in zip(sizes, p)]
    if any(not near[i] and x and x+gamma[i] > t for i, x in enumerate(v)):
        return
    a, owner = unpack(w, sizes, near)
    assert rank(a) == r
    kept = set()
    for i in reversed(range(len(sizes))):
        if not v[i]:
            continue
        prev = len(kept)
        new = [x for x in a if owner[x] == i]
        if near[i]:
            arc = [x for x in a if x in kept and not (pref[i] >> owner[x] & 1)]
            assert rank(arc) <= beta[i] <= p[i]
            groups = columns(arc, stats)
            assert len(groups) <= t
            if len(groups) == t:
                assert len(groups[-1]) <= p[i]+1-t
                kept.difference_update(groups[-1])
                stats["removals"] += 1
                stats["points removed"] += len(groups[-1])
            kept.update(new)
        else:
            assert gamma[i]+v[i] <= t
            kept.update(new[:v[i]])
            stats["opposite steps"] += 1
        z = [x for x in a if x in kept]
        assert down(z) <= t and len(kept)-prev >= v[i]
    assert sum(v) <= len(kept) <= rect(r, t, up(a))
    stats["widths"] += 1


def fixed_word(w, v, stats, extra=False):
    sizes = tuple(map(abs, v))
    pref = data(w, v)
    r, beta, gamma = measure(sizes, pref)
    p = [max(x-1, y) for x, y in zip(sizes, beta)]
    near = [False]*len(w)
    for u in w:
        near[abs(u)-1] = (v[abs(u)-1]*u < 0)
    caps = [p]
    if extra:
        caps.append([max(b, r-2) for b in p])
    for budgets in caps:
        for t in range(1, r+1):
            trim(w, sizes, near, pref, r, beta, gamma, budgets, t, stats)
    if all(a or x == 1 or x+g <= b+2
           for a, x, g, b in zip(near, sizes, gamma, p)):
        stats["binomial words"] += 1
        for m in r, r+3:
            for k in range(1, (m+1)//2+1):
                lhs = sum(J(m, k, x, y) for x, y in zip(sizes, beta))
                assert lhs <= F(m, k, r)
                stats["binomial terms"] += 1


def obstruction():
    x = [5, 4, 3, 9, 10, 11, 0, 1, 2, 8, 7, 6, 12, 13, 14]
    eps = [1]*3 + [-1]*6 + [1]*3 + [-1]*3
    sizes = [3]*6 + [6]*3 + [3]*6
    n = len(x)
    pref = tuple(sum(1 << j for j in range(i+1, n) if eps[i]*(x[j]-x[i]) > 0)
                 for i in range(n))
    assert measure(sizes, pref)[0] == 11
    assert measure([s+1 for s in sizes], pref)[0]-1 == 13

    @lru_cache(None)
    def chain(mask):
        if not mask:
            return ()
        bit = mask & -mask
        i = bit.bit_length()-1
        rest = mask ^ bit
        return max(chain(rest), (i,)+chain(rest & ~pref[i]), key=len)

    full = (1 << n)-1
    assert len(chain(full)) == 6
    # With each original block internally an F-clique, a partial deletion
    # of a block has no effect on the maximum number in a G-clique.
    best = min(sum(sizes[i] for i in range(n) if not mask >> i & 1)
               for mask in range(full+1) if len(chain(mask)) < 6)
    assert best == 9


def main():
    stats = Counter()
    for n in range(1, 5):
        for perm in permutations(range(1, n+1)):
            for signs in product((-1, 1), repeat=n):
                w = tuple(x*y for x, y in zip(perm, signs))
                for v in product((-2, -1, 1, 2), repeat=n):
                    fixed_word(w, v, stats)
                    stats["small"] += 1
    rng = Random(56321)
    for _ in range(3600):
        n = rng.randrange(3, 15)
        signs = [rng.choice((-1, 1)) for _ in range(n)]
        w = tuple(signs[i-1]*i for i in rng.sample(range(1, n+1), n))
        prob = rng.choice((0, 0, .15, .5))
        v = tuple(signs[i]*rng.randint(1, 5)*(1 if rng.random() < prob else -1)
                  for i in range(n))
        fixed_word(w, v, stats, extra=True)
        stats["random"] += 1
    obstruction()
    print(dict(sorted(stats.items())))
    print("obstruction: height 6, rank 11, extended rank 13, minimum cost 9")


if __name__ == "__main__":
    main()
