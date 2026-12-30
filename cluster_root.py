"""Checks for 指定点与两侧的分解.md. Python 3.10+, standard library."""
from functools import lru_cache
from itertools import combinations
from math import comb

from cluster_half import layer_points, usable
from convex_check import max_convex, turn
from rotation_balls import C


@lru_cache(None)
def H(m, l):
    return sum(comb(m, k) for k in range(l))


def rank(o, group):
    return usable(group, (o,)) if group else 0


def chain(group, sign):
    """Length in edges of a path with prescribed signs on consecutive triples."""
    d = {}
    best = 0
    for j, y in enumerate(group):
        for i, x in enumerate(group[:j]):
            d[x, y] = 1 + max((d[z, x] for z in group[:i] if sign*turn(z, x, y) > 0),
                              default=0)
            best = max(best, d[x, y])
    return best


def partition(o, group, middle, sign):
    """Return ordered C and the two sides if all local orientation tests hold."""
    assert middle and set(middle) <= set(group) and sign in (-1, 1)
    center = tuple(sorted(middle, key=lambda x: sum(sign*turn(o, y, x) > 0 for y in middle)))
    if any(sign*turn(o, x, y) <= 0 for x, y in combinations(center, 2)):
        return None
    a, b = [], []
    for z in group:
        if z in middle:
            continue
        side = 1 if sign*turn(o, center[0], z) > 0 else -1
        if any(sign*side*turn(x, y, z) <= 0 for x, y in combinations((o, *center), 2)):
            return None
        (a if side == 1 else b).append(z)
    if any(turn(o, x, y)*turn(z, x, y) <= 0
           for side in (a, b) for x, y in combinations(side, 2) for z in center):
        return None
    return center, tuple(a), tuple(b)


def verify_node(o, group, m, middle, sign):
    center, left, right = partition(o, group, middle, sign)
    a, b = chain(center, sign), chain(center, -sign)
    l, t, y = (rank(o, side) for side in (group, left, right))
    assert t+a+1 <= l and y < l and y+b <= m and l <= m
    assert t+y <= l and a+b <= m+1
    assert len(center) <= comb(a+b, a) == C(m, a, b)
    bound = H(m, t)+H(m, y)+C(m, a, b)
    assert len(group) <= bound <= H(m, l)
    if t > 0:
        if y <= m-2:
            assert H(m, l)-bound >= m-2
        else:
            assert (l, t, y) == (m, 1, m-1)
            assert H(m, l)-bound >= m-2-a
    return l, t, y, a, b


def samples(limit):
    for m in range(1, limit+1):
        z = layer_points(m)
        o, = z[0]
        assert len(max_convex(sum(z, []))) == m+1
        for i in range(1, m+1):
            group = sum(z[i:], [])
            l, t, y, a, b = verify_node(o, group, m, z[i], -1)
            assert (l, t, y, a) == (m-i+1, 0, m-i, m-i)
            assert b == (i if i < m else 0)
            assert len(group) == H(m, l)
        if m >= 2:
            group = sum(z[1:], [])
            l, t, y, a, b = verify_node(o, group, m, z[1][:-1], -1)
            assert (l, t, y, a) == (m, 1, m-1, m-2)
            short = z[m-1][:2]+z[m]
            l, t, y, a, b = verify_node(o, short, m, short[:1], -1)
            assert (l, t, y, a, b) == (2, 1, 1, 0, 0)
            assert H(m, l)-len(short) == m-2
            for i in range(m-2, 0, -1):
                short = z[i]+short
                l, t, y, a, b = verify_node(o, short, m, z[i], -1)
                assert t == 0 and H(m, l)-len(short) == m-2
            assert len(max_convex([o, *short])) == m+1
        print('m', m, 'full size', 2**m, 'all', m, 'nonempty tails checked')


def obstruction():
    o = (2, 2)
    z = [(1, 2), (4, 1), (3, 3), (0, 4), (1, 0)]
    assert len(max_convex([o, *z])) == 4 and rank(o, z) == 3
    valid = []
    for k in range(1, len(z)+1):
        for middle in combinations(z, k):
            for sign in (1, -1):
                plan = partition(o, z, middle, sign)
                if plan:
                    center, left, right = plan
                    assert len(center) == 1
                    assert rank(o, left) == rank(o, right) == 2
                    valid.append((z.index(center[0])+1, sign))
    assert sorted(valid) == [(i, s) for i in range(1, 4) for s in (-1, 1)]
    print('six-point example, possible first groups and orientations', valid)


def numeric(limit):
    count = 0
    for m in range(1, limit+1):
        for l in range(1, m+1):
            for t in range(l):
                for y in range(1+min(l-1, l-t)):
                    for s in range(1, l-t+1):
                        gap = H(m, l)-H(m, t)-H(m, y)-C(m, s-1, m-y)
                        assert gap >= 0
                        if t and y <= m-2:
                            assert gap >= m-2
                        if t and y == m-1:
                            assert (l, t, gap) == (m, 1, m-1-s)
                        if not t:
                            assert (gap == 0) == (y < s == l)
                        count += 1
    print('inequality and slack checks', count)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('assertions are required')
    numeric(32)
    obstruction()
    samples(7)
