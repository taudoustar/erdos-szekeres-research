"""Checks for 旋转方向与二进制球.md. Standard Python 3 only.

python rotation_balls.py --test
python rotation_balls.py 7 4 4 5 2 2
"""
from argparse import ArgumentParser
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, product
from math import comb
from random import Random


@lru_cache(None)
def B(m, p):
    return sum(comb(m, i) for i in range(min(m, p) + 1))


@lru_cache(None)
def F(m, p, l, d):
    """Intersection at distance d. Centers are 0 and the first d unit bits."""
    if min(p, l) < 0:
        return 0
    return sum(comb(d, j) * B(m-d, min(p-j, l-d+j)) for j in range(d+1))


def G(m, p, l, a):
    return F(m, p, l, min(m, max(0, p+l-2*a)))


def U(m, p, l, k, a, b):
    return G(m, p, l, a) + G(m, p, k, b) - B(m, p)


def C(m, l, k):
    if l+k <= m:
        return comb(l+k, l)
    return B(m, l)+B(m, k)-2**m


def J(m, l, p):
    if not min(l, p):
        return 1
    return C(m, l, p-1) + comb(min(m-1, l+p-2), p-1)


def check_identities(limit):
    counts = [0, 0, 0, 0]
    for m in range(limit+1):
        for p, l in product(range(m+1), repeat=2):
            assert G(m, p, l, 0) == C(m, p, l)
            if min(p, l):
                assert G(m, p, l, 1) == C(m, p, l) + max(0, m+1-p-l)*comb(p+l-2, p-1)
            for d in range(m+1):
                if m <= 8:
                    c = (1 << d)-1
                    assert F(m, p, l, d) == sum(
                        w.bit_count() <= p and (w ^ c).bit_count() <= l
                        for w in range(1 << m))
                if d:
                    assert F(m, p, l, d-1) >= F(m, p, l, d)
                    if (d-p-l) % 2 == 0:
                        assert F(m, p, l, d-1) == F(m, p, l, d)
                counts[0] += 1
            for a in range(m+1):
                if l < m and a < p:
                    assert G(m, p, l, a) + G(m, p, m-l-1, p-a-1) == B(m, p)
                    counts[1] += 1
                if a < p and a <= l:
                    w = min(m, p+l-2*a-1)
                    delta = sum(comb(w, j)*comb(m-w, p-j) for j in range(p-a, p+1))
                    assert G(m, p, l, a) - G(m, p-1, l, a) == delta
                    counts[2] += 1
                if 1 <= a <= min(p, l) and p+l-2*a < m:
                    assert G(m, p, l, a) == G(m-1, p, l, a) + G(m-1, p-1, l-1, a-1)
                    counts[3] += 1
    print("F / split / increment / dimension", *counts)


def check_induction(limit):
    states = normal = pascal = cuts = 0
    for m in range(1, limit+1):
        for l, k in product(range(1, m+1), repeat=2):
            for i in range(l):
                j = min(k-1, m-1-i)
                assert C(m, i, k)+C(m, l, j) <= C(m, l, k)
                assert C(m, i, k-1)+C(m, l, j) <= J(m, l, k)
                if k >= 2:
                    assert J(m, i, k)+C(m, l, min(j, k-2)) <= J(m, l, k)
                cuts += 1
            if k < m:
                assert C(m, min(l-1, m-k-1), k)+J(m, l, k) <= G(m, k, l, 1)
            if l+k < m:
                continue
            for p in range(m+1):
                for a, b in product(range(p+1), repeat=2):
                    if p > a+b+1:
                        continue
                    cap = U(m, p, l, k, a, b)
                    assert cap >= 1
                    states += 1
                    if a >= l or b >= k:
                        assert cap >= C(m, l, k)
                        continue
                    if a+b == p-1:
                        assert cap >= U(m, p-1, l, k, a, b)
                        continue
                    if not a or not b:
                        assert cap >= C(m, l if not a else p, p if not a else k)
                        continue
                    d = min(m, l+k-1)
                    for i in range(d-k, l):
                        j = d-i-1
                        if j < 0 or j >= k:
                            continue
                        for t in range(max(0, p-1-b), a):
                            s = p-1-t
                            left = U(d, p, i, k, t, b)
                            right = U(d, p, l, j, a, s)
                            assert left+right == U(d, p, l, k, a, b) <= cap
                            if d == m:
                                normal += 1
                            else:
                                pascal += 1
    print("states / fixed dimension / dimension drop / cut recursion", states, normal, pascal, cuts)


def join(left, right, high=True):
    """x-coordinates are consecutive. All inequalities hold over integers."""
    h = max(y for _, y in left+right) - min(y for _, y in left+right)
    v = (len(left)+len(right)+1)*(h+1)
    if not high:
        v = -v
    return left + tuple((x+len(left), y+v) for x, y in right)


@lru_cache(None)
def attain(m, l, k):
    if not min(l, k):
        return ((0, 0),)
    return join(attain(m, l-1, k), attain(m, l, min(k-1, m-l)))


def signed_trees(n):
    if n == 1:
        yield ((0, 0),)
        return
    for i in range(1, n):
        for left in signed_trees(i):
            for right in signed_trees(n-i):
                for high in (True, False):
                    yield join(left, right, high)


def random_tree(n, rng):
    if n == 1:
        return ((0, 0),)
    r = rng.randrange(1, n)
    return join(random_tree(r, rng), random_tree(n-r, rng), rng.randrange(2))


def edges(points):
    seq = []
    for i, j in combinations(range(len(points)), 2):
        x, y = points[i]
        z, w = points[j]
        seq.append((Fraction(w-y, z-x), i, j))
    seq.sort()
    groups = [[]]
    for idx, (s, i, j) in enumerate(seq):
        if idx and seq[idx-1][0] != s:
            groups.append([])
        groups[-1].append((i, j))
    for group in groups:
        assert len({x for pair in group for x in pair}) == 2*len(group)
    return groups


def length(n, directed):
    rank = [0]*n
    for group in directed:
        for i, j in group:
            rank[j] = max(rank[j], rank[i]+1)
    return max(rank)


def polygon(n, groups):
    """Exact cup and cap lengths at every pair of common endpoints."""
    def table(seq):
        rows = [[0]*n for _ in range(n)]
        for group in seq:
            for i, j in group:
                rows[i][j] = max(rows[i][j], 1)
                for x in range(i):
                    if rows[x][i]:
                        rows[x][j] = max(rows[x][j], rows[x][i]+1)
        return rows
    lower, upper = table(groups), table(reversed(groups))
    return max(lower[i][j]+upper[i][j] for i, j in combinations(range(n), 2))


def planes(points):
    n = len(points)
    forward = edges(points)
    reverse = [[(j, i) for i, j in group] for group in forward]
    m = polygon(n, forward)-1
    l, k = length(n, forward), length(n, reverse)
    assert max(l, k) <= m <= l+k and n <= C(m, l, k)
    samples = strict = 0
    for H, K, h, r in ((forward, reverse, l, k), (reverse, forward, k, l)):
        for t in range(len(H)):
            a, b = length(n, H[t:]), length(n, K[:t])
            p = length(n, H[t:]+K[:t])
            value = U(m, p, h, r, a, b)
            assert n <= value <= min(B(m, p), G(m, p, h, a), G(m, p, r, b))
            strict += (value < min(C(m, l, k), G(m, p, h, a), G(m, p, r, b)))
            samples += 1
    return samples, strict


def test(max_n):
    check_identities(25)
    check_induction(11)
    sharp = 0
    for m in range(1, 8):
        for l, p in product(range(1, m+1), repeat=2):
            x = attain(m, min(l-1, m-p), p-1)
            y = attain(m, l, p-1)
            z = join(x, y)
            n = len(z)
            assert n == J(m, l, p)
            direct = edges(z)
            assert length(n, direct) <= l
            assert length(n, reversed(direct)) == p
            assert all(length(len(t), reversed(edges(t))) < p for t in (x, y))
            assert polygon(n, direct) <= m+1
            sharp += 1
    print("integer equality examples for the cut theorem", sharp)
    total = views = strict = 0
    rng = Random(71)
    for n in range(2, max_n+1):
        for points in signed_trees(n):
            v, s = planes(points)
            total += 1
            views += v
            strict += s
    for _ in range(100):
        v, s = planes(random_tree(rng.randint(8, 22), rng))
        total += 1
        views += v
        strict += s
    print("integer sets / rotations / strict improvements over all three separate bounds",
          total, views, strict)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--test", action="store_true")
    parser.add_argument("--max-n", type=int, default=7)
    parser.add_argument("params", type=int, nargs="*", help="m p l k a b")
    args = parser.parse_args()
    if args.test:
        test(args.max_n)
    elif len(args.params) == 6:
        print(U(*args.params))
    else:
        parser.error("supply --test or m p l k a b")
