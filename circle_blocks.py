"""Integer construction and cut obstructions for 两列与公共尾段.md.

The signed permutation w describes directions. If w[k] = sign * i, use
sign * (1,k) for group i, with k and i numbered from one. Lengths are
given in chronological order. A negative length means epsilon = -1.
"""
from argparse import ArgumentParser
from csv import writer
from itertools import combinations, permutations, product
from random import Random

from cluster_half import usable
from cluster_root import chain
from convex_check import hull, max_convex, turn
from interval_wedge import peak
from rotation_balls import C, attain
from turn_strips import measure, sharp

UNCUT = (1, -2, -3, 5, 4, 6)
MIXED = (-3, 1, 6, -5, 4, -2), (-2, 3, 2, 2, 4, -3)


def axes(w):
    n = len(w)
    assert sorted(map(abs, w)) == list(range(1, n+1))
    q = [None]*n
    for j, u in enumerate(w, 1):
        q[abs(u)-1] = (1 if u > 0 else -1, j)
    return q


def side(q, i, j):
    a, x = q[i]
    b, y = q[j]
    return a*b*(1 if y > x else -1)


def circular(w, lengths, slow=False):
    n = len(w)
    assert len(lengths) == n
    q = axes(w)
    pref = [sum(1 << j for j in range(i+1, n) if lengths[i]*side(q, i, j) > 0)
            for i in range(n)]
    l, b, g = measure(tuple(map(abs, lengths)), pref)
    if slow:
        # A second calculation. Test every short arc starting at a direction.
        def arcs(ids):
            return max((peak([(j+1, lengths[j]) for j in sorted(
                ids, key=lambda j: (pos[j]-pos[t]) % (2*n))
                if (pos[j]-pos[t]) % (2*n) < n]) for t in ids), default=0)
        pos = [k+n*(a < 0) for a, k in q]
        assert arcs(range(n)) == l
        for i in range(n):
            assert arcs([j for j in range(i+1, n) if not (pref[i] >> j) & 1]) == b[i]
            assert arcs([j for j in range(i+1, n) if (pref[i] >> j) & 1]) == g[i]
    return l, b, g


def construct(w, lengths, m):
    q = axes(w)
    n = len(w)
    l, b, g = circular(w, lengths, slow=True)
    assert l <= m
    base = 64*(n+1)
    offsets = []
    for (a, r), s, t in zip(q, lengths, b):
        e = 1 if s > 0 else -1
        local = attain(m, abs(s)-1, m-t)
        delta = 1+8*max(abs(y) for _, y in local)
        offsets.append([(a*8*delta*e*x, a*((8*e*r+1)*delta*x+e*y)) for x, y in local])
    scale = 16*(n+1)*(1+max((abs(z) for row in offsets for p in row for z in p), default=0))
    groups = []
    for i, ((a, r), row) in enumerate(zip(q, offsets)):
        z = a*scale*base**(i+1)
        groups.append([(z+x, r*z+y) for x, y in row])
    return groups


def verify(w, lengths, m):
    groups = construct(w, lengths, m)
    q = axes(w)
    l, b, g = circular(w, lengths)
    earlier = [(0, 0)]
    for i, (row, s, t) in enumerate(zip(groups, lengths, b)):
        assert len(row) == C(m, abs(s)-1, m-t)
        assert chain(row, 1) == abs(s)-1
        assert chain(row, -1) == (m-t if abs(s) > 1 else 0)
        assert all(turn(x, y, z) > 0 for x, y in combinations(row, 2) for z in earlier)
        for j in range(i+1, len(w)):
            a = side(q, i, j)
            assert all(a*turn(z, x, y) > 0 for z, x, y in product(earlier, row, groups[j]))
            assert all(a*s*turn(x, y, z) > 0 for x, y in combinations(row, 2) for z in groups[j])
        earlier.extend(row)
    assert not w or usable(earlier[1:], earlier[:1]) == l
    k = len(max_convex(earlier))
    assert l+1 <= k <= m+1
    return earlier, k


def example(m, h):
    p = sharp(m, h)
    # X clockwise preferred, Y counterclockwise. The suffix rank is h.
    seq = tuple(-x for x in p)+tuple(range(-h, 0))
    xs = [i+1 for i, x in enumerate(p) if x > 0]
    ys = [-(i+1) for i, x in enumerate(p) if x < 0]
    tail = list(range(len(p)+1, len(seq)+1))
    w = tuple(xs+ys[::-1]+tail)
    return w, seq


def obstructions():
    n = len(UNCUT)
    seq = [x for x in UNCUT if x > 0]+[-x for x in UNCUT if x < 0]
    l, _, _ = circular(UNCUT, [1]*n, True)
    cuts = [peak([(x, 1) for x in seq[t:]+seq[:t]]) for t in range(n)]
    assert l == 3 and cuts == [4]*n
    print('cut obstruction', seq, 'circular', l, 'rotations', cuts)
    w, sizes = MIXED
    l, beta, _ = circular(w, sizes, True)
    assert (l, beta) == (7, [5, 6, 4, 3, 0, 0])
    # Precompute the peak length on every ordered subword, including signs.
    from functools import lru_cache
    @lru_cache(None)
    def lam(p):
        return peak([(abs(x), abs(sizes[abs(x)-1])*(1 if x > 0 else -1)) for x in p])
    passed = [0]*(len(w)+2)
    for p in permutations(range(1, len(w)+1)):
        for e in product((-1, 1), repeat=len(w)):
            a = tuple(x*y for x, y in zip(p, e))
            passed[0] += 1
            if lam(a) > l:
                continue
            passed[1] += 1
            for i, b in enumerate(beta, 1):
                j = next(t for t, x in enumerate(a) if abs(x) == i)
                if lam(a[:j] if a[j] > 0 else a[j+1:]) > b:
                    break
                a = a[:j]+a[j+1:]
                passed[i+1] += 1
    assert passed[-1] == 0
    print('reordering obstruction, counts', passed)


def tests():
    obstructions()
    n = 0
    for m in range(2, 7):
        for h in range(1, m):
            p, k = verify(*example(m, h), m)
            assert len(p) == 2**m and k == m+1 and (0, 0) not in hull(p)
            n += 1
    print('sharp integer examples with interior root', n)
    rng = Random(9385)
    tested = inside = 0
    while tested < 250:
        size = rng.randint(1, 9)
        w = rng.sample(range(1, size+1), size)
        w = tuple(x*rng.choice((-1, 1)) for x in w)
        lengths = tuple(rng.choice((-3, -2, -1, 1, 1, 2, 3)) for _ in w)
        l = circular(w, lengths)[0]
        if l > 6:
            continue
        p, k = verify(w, lengths, rng.randint(max(2, l), 6))
        tested += 1
        inside += (0, 0) not in hull(p)
    print('other integer tests', tested, 'interior root', inside)
    p, k = verify(*MIXED, 7)
    print('reordering obstruction, points', len(p), 'global', k)


def main():
    if not __debug__:
        raise RuntimeError('assertions are required')
    p = ArgumentParser(description=__doc__)
    p.add_argument('--test', action='store_true')
    p.add_argument('--save')
    args = p.parse_args()
    if args.test:
        tests()
    w, s = example(5, 2)
    points, k = verify(w, s, 5)
    print('w', w, 'eps * size', s, 'profile', circular(w, s))
    print('size', len(points), 'largest convex subset', k, 'hull size', len(hull(points)))
    if args.save:
        with open(args.save, 'w', newline='', encoding='utf-8') as f:
            out = writer(f, lineterminator='\n')
            out.writerow(('x', 'y'))
            out.writerows(points)


if __name__ == '__main__':
    main()
