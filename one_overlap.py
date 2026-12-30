"""Checks for 首块两侧多一层.md. Uses Python 3.10+ and the local scripts."""
from argparse import ArgumentParser
from collections import Counter
from csv import writer
from functools import lru_cache
from itertools import permutations, product
from math import comb
from random import Random

from circle_blocks import axes, circular, side, verify as integer_check
from convex_check import hull
from free_cuts import choice
from nested_cuts import E, H


def T(r):
    return r*(r+1)//2


def first(s, p):
    return T(s)-T(p) if s > p else s


def cost(m, sizes, beta):
    return sum(E(m, s, p) for s, p in zip(sizes, beta))


def project(w, signed, ids):
    ids = sorted(ids)
    relabel = {i+1: j+1 for j, i in enumerate(ids)}
    return (tuple(relabel[abs(x)]*(1 if x > 0 else -1)
                  for x in w if abs(x) in relabel),
            tuple(signed[i] for i in ids))


def clip(w, signed, t=1):
    u, s = project(w, signed, [i for i, a in enumerate(signed) if abs(a) > t])
    return u, tuple(a-t if a > 0 else a+t for a in s)


def arm(w, signed, r, m):
    """Check the deficit proof, including every repeated shortening."""
    assert 1 <= r <= m and max(map(abs, signed), default=0) < r
    gap = []
    for i in range(r):
        u, s = clip(w, signed, i)
        lengths = tuple(map(abs, s))
        h, b, g = circular(u, s)
        v = r-i
        assert h <= v
        W = cost(v, lengths, b)
        gap.append(2**v-1-W)
        if i:
            if s:
                assert abs(s[0])+1+g[0] <= v
                changed = (s[0]+(1 if s[0] > 0 else -1),)+s[1:]
                h2, b2, _ = circular(u, changed)
                assert h2 <= v and b2 == b
                assert W < cost(v, tuple(map(abs, changed)), b2) <= 2**v-1
            assert gap[-1] >= 1
        else:
            j = sum(first(a, p) for a, p in zip(lengths, b))
            assert gap[0] >= T(r)-j >= 0
            loss = H(m, r)-cost(m, lengths, b)
    if m > r:
        tot = sum(comb(m-r+i-1, i)*v for i, v in enumerate(gap))
        assert loss >= tot
    assert loss >= comb(m-1, r-1)-1 + T(r)-j
    return loss


def audit(w, signed, extra=0, thorough=False):
    n = len(w)
    l, b, g = circular(w, signed, slow=thorough)
    p, q = b[0], g[0]
    if p+q > l+1:
        return 'outside'
    m = l+extra
    s = tuple(map(abs, signed))
    W = cost(m, s, b)
    assert W <= H(m, l)
    if p+q <= l:
        assert H(m, p)+H(m, q)+E(m, s[0], p) <= H(m, l)
        return 'sum at most rank'
    if extra:
        u, a = clip(w, signed)
        v, bp, _ = circular(u, a)
        h = cost(m-1, s, b)
        j = cost(m-1, tuple(map(abs, a)), bp)
        assert v < l and W <= h+j and h <= H(m-1, l) and j <= H(m-1, l-1)
        return 'extra'
    assert p+q == m+1 and min(p, q) >= 2 and 1 <= s[0] <= p-1
    assert H(m, p)+H(m, q) == 2**m
    D = 2**m-W+E(m, s[0], p)
    G = comb(m-1, p-1)-1
    J = sum(first(a, t) for a, t in zip(s, b))
    assert J <= T(m)
    axes0 = axes(w)
    A = [i for i in range(1, n) if side(axes0, 0, i)*signed[0] < 0]
    B = [i for i in range(1, n) if i not in A]
    missing = False
    for ids, r in ((A, p), (B, q)):
        u, v = project(w, signed, ids)
        h, beta, _ = circular(u, v)
        assert h == r
        old = sum(E(m, s[i], b[i]) for i in ids)
        base = sum(first(s[i], b[i]) for i in ids)
        assert H(m, r)-old >= T(r)-base >= 0
        if max(map(abs, v)) < r:
            missing = True
            if thorough:
                arm(u, v, r, m)
            assert H(m, r)-old >= G+T(r)-base
        else:
            assert abs(v[0]) == r
        for i, a in zip(ids, beta):
            assert a <= b[i]
            assert E(m, s[i], a)-E(m, s[i], b[i]) >= first(s[i], a)-first(s[i], b[i])
    jgap = T(p)+T(q)+s[0]-J
    assert jgap >= 0
    if missing:
        assert D >= G+jgap
        assert G+jgap >= E(m, s[0], p)+1
        return 'missing, final unit' if G < E(m, s[0], p)+1 else 'missing'
    x, y = (p, q) if A[0] == 1 else (q, p)
    assert s[1] == x and b[1] >= y
    if b[1] < x:
        assert D >= comb(m, x) >= E(m, s[0], p)+1
        return 'both, low'
    z = max(x, y)
    gap = comb(m, x-1)-comb(m-z+x-1, x-1)
    assert D >= gap+jgap and gap+jgap >= E(m, s[0], p)+1
    return 'both, final unit' if gap < E(m, s[0], p)+1 else 'both, high'


def sharp_arm(r):
    assert r >= 2
    return tuple(range(r+1, 2, -1))+(1, 2), (r-1, 1)+tuple(range(r-1, 0, -1))


def sharp_over(m):
    assert m >= 3
    return (1, -3, 4, -2, -5), (2-m, 1, 1, m-1, 1)


def tests(save):
    sharp = 0
    for m in range(2, 24):
        for r in range(2, m+1):
            assert arm(*sharp_arm(r), r, m) == comb(m-1, r-1)-1
            sharp += 1
    print('sharp deficit parameters', sharp)
    for m in range(3, 25):
        w, s = sharp_over(m)
        assert choice(w, s) is None
        assert audit(w, s, thorough=True) == 'missing, final unit'
        l, b, g = circular(w, s)
        assert (l, b[0], g[0]) == (m, m-1, 2)
        assert cost(m, tuple(map(abs, s)), b) == 2**m-1
        if m <= 7:
            points, k = integer_check(w, s, m)
            assert len(points) == 2**m and k == m+1 and (0, 0) not in hull(points)
            if save and m == 6:
                with open(save, 'w', newline='', encoding='utf-8') as f:
                    out = writer(f, lineterminator='\n')
                    out.writerow(('x', 'y'))
                    out.writerows(points)
                print(save, len(points), 'points, hull', len(hull(points)), 'maximum', k)
    print('sharp overlap parameters 3..24, integer examples 3..7')

    stats = Counter()
    words = 0
    for ids in permutations(range(2, 6)):
        for z in product((-1, 1), repeat=4):
            w = (1,)+tuple(i*a for i, a in zip(ids, z))
            if choice(w, (1,)*5) is not None:
                continue
            words += 1
            before = sum(stats.values())-stats['outside']
            for s in product((-3, -2, -1, 1, 2, 3), repeat=5):
                stats[audit(w, s)] += 1
            assert sum(stats.values())-stats['outside'] > before
    assert words == 32 and sum(stats.values()) == 32*6**5
    print('five blocks, directions', words, 'cases', sum(stats.values()), stats)
    rng = Random(46102)
    stats = Counter()
    for _ in range(4000):
        n = rng.randint(3, 12)
        w = tuple(i*rng.choice((-1, 1)) for i in rng.sample(range(1, n+1), n))
        s = tuple(rng.randint(1, 4)*rng.choice((-1, 1)) for _ in range(n))
        k = audit(w, s, thorough=True)
        stats[k] += 1
        audit(w, s, 2)
    print('random words', sum(stats.values()), stats)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('assertions are required')
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--test', action='store_true')
    parser.add_argument('--save', help='write the 64-point example as CSV')
    args = parser.parse_args()
    if args.test:
        tests(args.save)
    else:
        print(sharp_over(6))
