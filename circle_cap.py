"""Integral checks for 任意方向的块长差额.md. Python 3.10+, local modules.

Directions use circle_blocks.py. Lengths are signed, in chronological order.
"""
from argparse import ArgumentParser
from collections import Counter
from csv import writer
from functools import lru_cache
from itertools import permutations, product
from math import comb
from random import Random

from capped_blocks import bound
from circle_blocks import axes, circular, side, verify
from convex_check import hull
from nested_cuts import H
from turn_strips import measure


def tri(a):
    return a*(a+1)//2


def shift(v, t):
    return tuple(a+t if a > 0 else a-t for a in v)


def data(w, v):
    q = axes(w)
    return tuple(sum(1 << j for j in range(i+1, len(v))
                     if a*side(q, i, j) > 0) for i, a in enumerate(v))


def short(w, indices):
    q = axes(w)
    return not indices or any(all(i == j or side(q, i, j) > 0 for j in indices)
                              for i in indices)


def check_trim(w, v, t, stats, slow):
    """Retain only lengths above the threshold. Check the two perturbations."""
    b = tuple(map(abs, v))
    r0 = circular(w, v, slow)[0]
    # This function is used only when all lengths exceed t.
    C = max(b)
    L = r0-C
    r = r0-t
    S = sum(b)-len(b)*t
    D = tri(r)-S
    assert C*D >= t*tri(L)
    if t >= L:
        assert D >= tri(L)
    else:
        assert 2*D >= t*(L+1)
        assert S <= tri(r)-tri(L)+tri(L-t)+t*(L-t)//2
    stats['words'] += 1
    if t == 0:
        return
    # Put a copy beside the final block on its G side.
    n = len(v)
    z = n+1 if n in w else -n-1
    i = w.index(n if z > 0 else -n)
    i += v[-1] < 0
    zword = w[:i]+(z,)+w[i:]
    enlarged = v+(t,)
    assert data(zword, enlarged)[-2] == 0
    assert circular(zword, enlarged)[0] == r0
    assert (sum(abs(x)-t+1 for x in enlarged)
            + sum(max(0, x-t-1) for x in b) == 2*S+1)
    stats['copies'] += 1
    if t >= L and C < r0:
        f = data(w, v)
        a = b.index(C)
        assert not f[a] and all(not (h >> a & 1) for h in f[:a])
        d = tuple(x-1 for i, x in enumerate(b) if i != a)
        a2 = project(f, [i for i in range(n) if i != a])
        assert measure(d, a2)[0] <= r0-2
        stats['deletions'] += 1


def project(f, keep):
    return tuple(sum(1 << b for b, j in enumerate(keep) if f[i] >> j & 1)
                 for i in keep)


def active(w, s, p, r, c, t, k):
    return [i for i in range(len(w)) if s[i] >= k
            and (p[i]+2 <= c or p[i]+k+t <= r)]


def moments(w, v, m, r, c, t, stats, sharp=False):
    s = tuple(map(abs, v))
    f = data(w, v)
    ranks = measure(s, f)
    p = tuple(max(a-1, x) for a, x in zip(s, ranks[1]))
    assert 0 < c <= r <= m and max(s) <= c and max(p) < r
    assert measure(tuple(a+t for a in s), f)[0] <= r+t
    h = max(0, r-c-t)

    @lru_cache(None)
    def step(ids, m, r, c, t, k, cut):
        raw = tuple(s[i]-cut for i in ids)
        pref = project(f, ids)
        pp = tuple(p[i]-cut for i in ids)
        assert max(raw, default=0) <= c <= r <= m
        assert measure(tuple(a+t for a in raw), pref)[0] <= r+t
        assert all(max(a-1, d) <= b < r for a, d, b in
                   zip(raw, measure(raw, pref)[1], pp))
        a0 = bound(m, r, c, t, k)
        total = sum(comb(x, k)*comb(m-1-b, k-1) for x, b in zip(raw, pp))
        if k == 1:
            assert r-c-t <= 0
            assert total <= a0
            stats['triangles'] += 1
            return total, a0
        if m == r and (t == 0 or c == r):
            chosen = [i for i in ids if s[i]-cut >= k and p[i]-cut <= r-k]
            assert short(w, chosen)
            assert total <= a0
            stats['arc'] += 1
            return total, a0
        keep = tuple(i for i in ids if p[i]-cut < m-1)
        R, T = (r-1, t-1) if m == r else (r, t)
        a, cost = step(keep, m-1, R, c, T, k, cut)
        for d in range(1, c):
            sub = tuple(i for i in keep if s[i]-cut > d)
            if not sub:
                continue
            add, pay = step(sub, m-d-1, R-d, c-d, T+d, k-1, cut+d)
            a += add
            cost += pay
        assert a == total <= cost <= a0
        stats['steps'] += 1
        return total, a0

    total = rhs = 0
    certified = True
    ids = tuple(range(len(s)))
    for k in range(1, (m+1)//2+1):
        x = sum(comb(a, k)*comb(m-1-b, k-1) for a, b in zip(s, p))
        y = bound(m, r, c, t, k)
        if k >= 2:
            use = active(w, s, p, r, c, t, k)
            if k > h and short(w, use):
                assert step(ids, m, r, c, t, k, 0) == (x, y)
                if use and not short(w, ids):
                    stats['mixed'] += 1
            else:
                certified = False
        if sharp:
            assert x == y and certified
        total += x
        rhs += y
    assert rhs == H(m, c+1)-comb(m-r+c, c)+H(m, h)
    if certified and h <= 1:
        assert total <= rhs+t*h//2
        stats['combined'] += 1


def family(r):
    w = (1, *range(3, r+1), -r-1, 2)
    v = tuple((1 if i == 2 else -1)*min(r+1-i, r-2)
              for i in range(1, r+1))+(1,)
    return w, v


def checks(save):
    stats = Counter()
    for n in range(1, 5):
        for order in permutations(range(2, n+1)):
            for flags in product((-1, 1), repeat=n-1):
                w = (1,)+tuple(a*b for a, b in zip(order, flags))
                for v in product((-3, -2, -1, 1, 2, 3), repeat=n):
                    for t in range(min(map(abs, v))):
                        check_trim(w, v, t, stats, n <= 3)
    print('exhaustive', dict(stats), flush=True)
    rng = Random(46587)
    for _ in range(2000):
        n, c, t = rng.randint(2, 10), rng.randint(1, 6), rng.randint(0, 5)
        w = tuple(i*rng.choice([1, -1]) for i in rng.sample(range(1, n+1), n))
        v = tuple(rng.randint(1, c)*rng.choice([1, -1]) for _ in range(n))
        u = shift(v, t)
        check_trim(w, u, t, stats, False)
        r = circular(w, u)[0]-t
        if r <= 14:
            moments(w, v, r+rng.randrange(3), r, min(c, r), t, stats)
    for r in range(3, 18):
        w, v = family(r)
        assert not short(w, list(range(len(v))))
        for m in (r, r+2):
            moments(w, v, m, r, r-2, 1, stats, sharp=True)
        if r <= 7:
            points, k = verify(w, v, r)
            assert len(points) == 2**r-r and k == r+1 and (0, 0) not in hull(points)
            print('sharp', r, len(points), k, 'hull', len(hull(points)))
            if save and r == 6:
                with open(save, 'w', encoding='utf-8', newline='') as f:
                    writer(f).writerows([('x', 'y'), *points])
    print('total', dict(stats))


if __name__ == '__main__':
    parser = ArgumentParser()
    parser.add_argument('--test', action='store_true')
    parser.add_argument('--save')
    args = parser.parse_args()
    if not args.test:
        parser.error('use --test [--save FILE]')
    checks(args.save)
