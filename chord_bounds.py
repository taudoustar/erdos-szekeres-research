"""共端杯帽的双参数界，含阈值分组、相同标号的递推和单侧构造。Python 3.10+。"""
from argparse import ArgumentParser
from collections import defaultdict
from functools import lru_cache
from itertools import combinations
from math import comb
from random import Random

from tangent_pairs import (ranks, slope, turn, word, splice, lengths_at_endpoints, order)
from endpoint_exterior import mixed
from cup_exterior import example_set


def cap_bound(p, q, r, s):
    """最长杯、帽分别 p,q 条边。禁同端 r 边帽和 s 边杯。"""
    if min(p, q) < 1 or min(r, s) < 2:
        raise ValueError('p,q >= 1 and r,s >= 2')
    if r == 2:
        return 1+p*(comb(q+s-1, s-1)-1)
    M = 1 if q < r else comb(2*q-2+s-1, s-1)
    for k in range(r-1, 0, -1):
        M = 1+2*k*p*M
    return M


def upper(p, q, r, s):
    return min(comb(p+q, p), cap_bound(p, q, r, s), cap_bound(q, p, s, r))


@lru_cache(None)
def block(a, b):
    """横坐标为连续整数的普通杯帽下界。"""
    if not a or not b:
        return (0,)
    L, R = block(a-1, b), block(a, b-1)
    H = max([0]+[abs(y-x) for g in (L, R) for x, y in zip(g, g[1:])])
    step = (2*H+1)*(len(L)+len(R))
    return L+tuple(y-R[0]+step+L[-1] for y in R)


def lower(p, q, s):
    """r=2 时的取例。"""
    if min(p, q) < 1 or s < 2:
        raise ValueError('p,q >= 1 and s >= 2')
    k, extra = divmod(p+1, s)
    Y = [block(s-1, q)]*k
    if extra:
        Y.append(block(extra-1, q))
    return list(enumerate(mixed(Y, 1)))


def profiles(X):
    n = len(X)
    E = {(i, j): slope(X, i, j) for i, j in combinations(range(n), 2)}
    a, b = (lengths_at_endpoints(n, E, sign) for sign in (1, -1))
    p, q = max(map(max, a)), max(map(max, b))
    return a, b, p, q


def threshold(X, a, b, p, q):
    n = len(X)
    R = ranks(X, 1)
    vals = [1]+[R[i, i+1] for i in range(n-1)]+[p]
    s = 1+max([1]+[a[i][j] for i, j in combinations(range(n), 2) if b[i][j] >= 2])
    cnt = 0
    for t in range(1, p+1):
        G = [i for i in range(n) if vals[i] <= t <= vals[i+1]]
        assert all(a[i][j] < s for i, j in combinations(G, 2))
        assert len(G) <= comb(q+s-1, s-1)
        cnt += len(G)
    assert cnt >= n+p-1
    assert n <= cap_bound(p, q, 2, s)
    return p


def track(X, a, b, p, q):
    """从单点开始，两两配对得到相同旧串上各添一个字母的后代。"""
    n = len(X)
    R = ranks(X, 1)
    counts = [0, 0, 0]

    def visit(paths, k):
        labels = word(R, paths[0])
        assert len(labels) == k
        assert all(word(R, P) == labels for P in paths)
        assert all(P[-1] < Q[0] for P, Q in zip(paths, paths[1:]))
        counts[0] += 1
        if len(paths) == 1:
            return
        if k:
            s = 1+max([1]+[a[i][j] for i, j in combinations(range(n), 2) if b[i][j] >= k+1])
            G = [(path[0], path[-1]) for path in paths]
            assert all(b[G[i][0]][G[j][1]] >= k+1 for i, j in combinations(range(len(G)), 2))
            _, T = order(X, G)
            u, d = (lengths_at_endpoints(len(G), T, sign) for sign in (1, -1))
            assert k < q
            assert max(map(max, u)) < s and max(map(max, d)) <= 2*q-2
            assert len(paths) <= comb(2*q-2+s-1, s-1)
            counts[1] += 1
        children = defaultdict(list)
        for P, Q in zip(paths[::2], paths[1::2]):
            Y, i = splice(X, P, Q)
            w = word(R, Y)
            assert w[:i]+w[i+1:] == labels
            children[w].append(Y)
            counts[2] += 1
        assert len(children) <= (k+1)*p
        for group in children.values():
            visit(group, k+1)

    visit([(i,) for i in range(n)], 0)
    return counts


def test():
    rng = Random(63020)
    examples = [sorted(p) for _, p in example_set()
                if len({x for x, y in p}) == len(p)]
    examples += [[(i, rng.randrange(10**10)) for i in range(n)]
                 for n in range(3, 33) for _ in range(3)]
    totals = [0, 0, 0]
    tests = groups = bounds = 0
    for X in examples:
        for side in (1, -1):
            pts = [(x, side*y) for x, y in X]
            assert all(turn(pts, *e) for e in combinations(range(len(X)), 3))
            a, b, p, q = profiles(pts)
            groups += threshold(pts, a, b, p, q)
            h = track(pts, a, b, p, q)
            totals = [x+y for x, y in zip(totals, h)]
            tests += 1
            for r in range(2, q+2):
                s = 1+max([1]+[a[i][j] for i, j in combinations(range(len(X)), 2)
                                if b[i][j] >= r])
                assert len(X) <= upper(p, q, r, s)
                bounds += 1
    print(f'{tests} inputs, {groups} threshold groups, {totals[0]} families, '
          f'{totals[1]} contractions, {totals[2]} splices, {bounds} bounds.')
    cases = 0
    for s in range(2, 5):
        for p in range(1, 3*s):
            for q in range(1, 5):
                X = lower(p, q, s)
                k, e = divmod(p+1, s)
                assert len(X) == k*comb(q+s-1, q)+(comb(q+e-1, q) if e else 0)
                assert all(turn(X, *t) for t in combinations(range(len(X)), 3))
                a, b, u, d = profiles(X)
                assert u <= p and d <= q
                assert all(a[i][j] < s or b[i][j] < 2 for i, j in combinations(range(len(X)), 2))
                cases += 1
    print(f'{cases} lower constructions.')


def main():
    ap = ArgumentParser(description=__doc__)
    ap.add_argument('--test', action='store_true')
    ap.add_argument('--make', type=int, nargs=3, metavar=('P', 'Q', 'S'))
    ap.add_argument('--bound', type=int, nargs=4, metavar=('P', 'Q', 'R', 'S'))
    args = ap.parse_args()
    if args.test:
        test()
    if args.make:
        print('x,y')
        for x, y in lower(*args.make):
            print(x, y, sep=',')
    if args.bound:
        print(upper(*args.bound))
    if not args.test and not args.make and not args.bound:
        ap.print_help()


if __name__ == '__main__':
    main()
