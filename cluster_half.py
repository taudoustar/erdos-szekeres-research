"""Exact integer checks for 点簇与半圈计数.md. Python 3.10+, standard library."""
from functools import cmp_to_key
from itertools import combinations, product
from math import comb
from random import Random

from convex_check import hull, lower_example, max_convex, turn
from semicircle import clipped, realize, rect, verify


def usable(group, outside):
    """Longest counterclockwise list with all of outside left of every chord."""
    assert group and outside
    nxt = {x: {y for y in group if x != y and all(turn(x, y, d) > 0 for d in outside)}
           for x in group}
    best = 1
    for first in group:
        # All possible second vertices face away from outside[0] in a single
        # open half-plane based at first. Sort rays counterclockwise there.
        def compare(x, y):
            return -turn(first, x, y)
        seq = sorted(nxt[first], key=cmp_to_key(compare))
        endings = {}
        for i, x in enumerate(seq):
            endings[x] = {first: 2}
            for y in seq[:i]:
                if x not in nxt[y]:
                    continue
                endings[x][y] = 1 + max(length for z, length in endings[y].items()
                                        if turn(z, y, x) > 0)
            best = max(best, max(endings[x].values()))
    return best


def brute(group, outside):
    o = outside[0]
    for k in range(len(group), 0, -1):
        for sub in combinations(group, k):
            z = hull([o, *sub])
            if len(z) == k+1:
                at = z.index(o)
                seq = z[at+1:]+z[:at]
                if all(turn(a, b, d) > 0 for a, b in combinations(seq, 2) for d in outside):
                    return k
    raise AssertionError('empty cluster')


def profile(clusters, slow=False):
    assert len(clusters[0]) == 1
    o, = clusters[0]
    before = [o]
    values = []
    for i, group in enumerate(clusters[1:], 1):
        pos, neg = [], []
        for later in clusters[i+1:]:
            sign = turn(o, group[0], later[0])
            assert all(turn(d, x, y)*sign > 0 for d, x, y in product(before, group, later))
            (pos if sign > 0 else neg).extend(later)
        triple = []
        for outside in (before, before+pos, before+neg):
            k = usable(group, outside)
            if slow:
                assert k == brute(group, outside)
            triple.append(k)
        values.append(tuple(triple))
        before.extend(group)
    return values


def radial_substitution(w, values):
    """Signed word of the virtual directions, in the order of the input word."""
    groups = {}
    count = 0
    for i, (c, a, b) in enumerate(values, 1):
        block = clipped(c, a, b)
        groups[i] = [count+x for x in block]
        count += len(block)
    return tuple(z if x > 0 else -z for x in w for z in groups[abs(x)])


def layer_points(m):
    p = lower_example(m+2)
    start = 0
    layers = []
    for i in range(m+1):
        end = start+comb(m, i)
        layers.append(p[start:end])
        start = end
    return layers


def layers(limit):
    for m in range(1, limit+1):
        z = layer_points(m)
        values = profile(z, slow=m <= 5)
        assert values == [(m-i+1, 1, m-i+1) for i in range(1, m+1)]
        word = radial_substitution(tuple(range(-1, -m-1, -1)), values)
        assert verify(word)[0] == m
        assert len(word) == sum(rect(*t) for t in values) == comb(m+1, 2)
        assert len(max_convex(sum(z, []))) == m+1
        print('layers', m, 'points', 2**m, 'sum of weights', len(word))


def thickened(w, sizes, rng):
    centres = realize(w)
    scale = (1+max(abs(c) for pt in centres for c in pt))*10000
    z = [[(0, 0)]]
    used = [(0, 0)]
    for (a, b), size in zip(centres[1:], sizes):
        group = []
        while len(group) < size:
            v = (scale*a+rng.randrange(-50, 51), scale*b+rng.randrange(-50, 51))
            if v not in used and all(turn(x, y, v) for x, y in combinations(used, 2)):
                group.append(v)
                used.append(v)
        z.append(group)
    return z


def rooted(z):
    o, = z[0]
    others = sum(z[1:], [])
    for k in range(len(others), -1, -1):
        if any(len(hull([o, *sub])) == k+1 for sub in combinations(others, k)):
            return k
    raise AssertionError


def tests():
    rng = Random(5100)
    cases = strict = 0
    for n in range(1, 7):
        for _ in range(60):
            w = tuple(rng.choice((1, -1))*x for x in rng.sample(range(1, n+1), n))
            sizes = [1]*n
            for _ in range(rng.randrange(1, 12-n)):
                sizes[rng.randrange(n)] += 1
            z = thickened(w, sizes, rng)
            values = profile(z, slow=True)
            virtual = radial_substitution(w, values)
            r = verify(virtual)[0]
            m = rooted(z)
            assert r <= m
            assert len(virtual) == sum(rect(*t) for t in values) <= comb(m+1, 2)
            cases += 1
            strict += (len(virtual) > n)
    print('mixed instances', cases, 'weight exceeds number of clusters', strict)
    layers(7)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('assertions are required')
    tests()
