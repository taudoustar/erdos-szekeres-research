"""Triangle counting with two interleaved lists. Standard library, Python 3.10+.

python -B turn_strips.py --test
A positive length denotes list X, a negative one list Y.
The order of the tuple is chronological. h is the rank of the common suffix.
"""
from argparse import ArgumentParser
from functools import lru_cache
from itertools import product
from math import comb
from random import Random

from interval_wedge import F, J
from rotation_balls import C as cap


def measure(sizes, preferred):
    """General ordered two-colour instance. Bit i refers to index i, from 0."""
    n = len(sizes)
    assert len(preferred) == n and all(x > 0 for x in sizes)
    mask = (1 << n)-1
    @lru_cache(None)
    def rank(a):
        if not a:
            return 0
        bit = a & -a
        i = bit.bit_length()-1
        rest = a ^ bit
        return max(rank(rest), sizes[i]+rank(rest & preferred[i]),
                   1+rank(rest & ~preferred[i]))
    beta, gamma = [], []
    for i, u in enumerate(preferred):
        later = mask ^ ((2 << i)-1)
        assert u & ~later == 0
        beta.append(rank(later & ~u))
        gamma.append(rank(u))
    return rank(mask), beta, gamma


def two_lists(seq, h):
    """The appended terminal stands for any suffix of rank h."""
    sizes = tuple(map(abs, seq))+((h,) if h else ())
    pref = [sum(1 << j for j in range(i+1, len(seq)) if a*seq[j] < 0)
            for i, a in enumerate(seq)]+([0] if h else [])
    r, b, g = measure(sizes, pref)
    return r, b[:len(seq)], g[:len(seq)]


def normalize(seq, h):
    # Work back from the common suffix. The rank on either list plus the
    # suffix goes up by exactly one for each copy after splitting.
    level = [h, h]
    parts = []
    original = []
    for x in reversed(seq):
        r = int(x < 0)
        b, s = level[r], abs(x)
        original.append(b)
        for t in range(min(s, b+1), s+1):
            parts.append(-t if r else t)
            level[r] += 1
        assert level[r] == max(b+1, s)
    return tuple(reversed(parts)), original[::-1]


def rows(seq, d):
    # Pad each list *at the beginning*, in either order.
    px = d-sum(x > 0 for x in seq)
    py = d-sum(y < 0 for y in seq)
    assert min(px, py) >= 0
    X = [(0, 0)]*px
    Y = [(0, px)]*py
    for x in seq:
        if x > 0:
            X.append((x, len(Y)))
        else:
            Y.append((-x, len(X)))
    return X, Y


def grid(seq, h, l):
    d = l-h
    X, Y = rows(seq, d)
    A, B = [min((l-i-s for i, (s, before) in enumerate(P)), default=l)
            for P in (X, Y)]
    assert min(A, B) >= 0
    assert all(s <= B+y for s, y in X)
    assert all(t <= A+x for t, x in Y)
    # Check disjointness and the loss certificate, apart from any weights.
    L = l-A-B
    for i, (s, y) in enumerate(X):
        for j, (t, x) in enumerate(Y):
            assert (y <= j) != (x <= i)
            if i+j < L:
                if y <= j:
                    assert s <= B+j < l-A-i
                else:
                    assert t <= A+i < l-B-j
    return X, Y, A, B


def check(seq, h, extra=0, slow=False):
    l, b, g = two_lists(seq, h)
    m = l+extra
    u, expected = normalize(seq, h)
    assert b == expected
    ll, beta, gamma = two_lists(u, h)
    assert ll == l
    assert all(abs(s) <= r+1 for s, r in zip(u, beta))
    X, Y, a, c = grid(u, h, l)
    d = l-h
    total = 0
    for k in range(1, (m+1)//2+1):
        lhs = sum(J(m, k, abs(s), r) for s, r in zip(seq, b))
        assert lhs == sum(J(m, k, abs(s), r) for s, r in zip(u, beta))
        rhs = F(m, k, l)-F(m, k, h)
        assert lhs <= rhs
        total += lhs
        if slow:
            def w(i, j):
                return comb(i+extra, k-1)*comb(j, k-1)
            def tri(r):
                return sum(w(i, j) for i in range(d) for j in range(r-i))
            assert tri(l) == rhs
            assert sum(w(i, j) for P in (X, Y)
                       for i, (s, _) in enumerate(P) for j in range(s)) == lhs
            z = tri(l-a)+tri(l-c)-tri(l-a-c)
            assert lhs <= z <= rhs
            assert all(w(i, j) >= w(j, i) for i in range(d) for j in range(i, d))
    assert total == sum(cap(m, abs(s)-1, m-r) for s, r in zip(seq, b))
    assert total <= sum(comb(m, j) for j in range(h, l))
    return total


def sharp(m, h):
    assert 1 <= h < m
    return (h,)+(-1,)*(m-h)+tuple(range(m-1, h, -1))


def tests():
    small = normalized = 0
    for n in range(5):
        for seq in product((-3, -2, -1, 1, 2, 3), repeat=n):
            for h in range(4):
                normalized += (len(normalize(seq, h)[0]) != n)
                for e in (0, 2):
                    check(seq, h, e, slow=n < 4)
                    small += 1
    print('small cases incl. slack', small, 'inputs needing a split', normalized)
    rng = Random(35818)
    for case in range(1200):
        seq = tuple(rng.choice((-1, 1))*rng.randint(1, 8)
                    for _ in range(rng.randrange(2, 11)))
        check(seq, rng.randrange(10), rng.randrange(10), slow=case < 120)
    print('additional cases', 1200)
    count = 0
    for m in range(2, 21):
        for h in range(1, m):
            assert check(sharp(m, h), h) == sum(comb(m, j) for j in range(h, m))
            count += 1
    print('two-list equality cases', count)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('assertions are required')
    p = ArgumentParser(description=__doc__)
    p.add_argument('--test', action='store_true')
    if p.parse_args().test:
        tests()
    ex = sharp(5, 2)
    print('signed lengths', ex, 'common suffix rank', 2, 'contribution', check(ex, 2))
