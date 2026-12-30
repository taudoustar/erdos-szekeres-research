"""用下公切线压缩相离的点组，测试边标号、拼接与伸缩界。Python 3.10+ 标准库。"""
from argparse import ArgumentParser
from fractions import Fraction
from itertools import combinations
from random import Random


def turn(p, i, j, k):
    a, b = p[i]
    c, d = p[j]
    e, f = p[k]
    return (c-a)*(f-b)-(e-a)*(d-b)


def slope(p, i, j):
    return Fraction(p[j][1]-p[i][1], p[j][0]-p[i][0])


def tangent(p, left, right):
    """枚举下公切线的两个切点。左右组可以有不止两个点。"""
    assert left and right and left[-1] < right[0]
    x, = [(a, b) for a in left for b in right
          if all(turn(p, a, b, i) > 0 for i in left+right if i != a and i != b)]
    return x


def order(p, groups):
    contacts = {(i, j): tangent(p, groups[i], groups[j])
                for i, j in combinations(range(len(groups)), 2)}
    slopes = {e: slope(p, *a) for e, a in contacts.items()}
    for i, j, k in combinations(range(len(groups)), 3):
        a, b, c = slopes[i, j], slopes[i, k], slopes[j, k]
        assert min(a, c) < b < max(a, c)
    return contacts, slopes


def lengths_at_endpoints(n, slopes, sign):
    """固定首尾的最长链。斜率可以是公切线斜率。"""
    d = [[-n]*n for _ in range(n)]
    for i in range(n):
        d[i][i] = 0
    for i, j in sorted(slopes, key=slopes.get, reverse=sign < 0):
        for a in range(i+1):
            d[a][j] = max(d[a][j], d[a][i]+1)
    return d


def ranks(p, sign):
    """I 和 R。sign=1 为杯，sign=-1 为帽，均按边数计。"""
    n = len(p)
    last = {}
    for i, j in combinations(range(n), 2):
        last[i, j] = 1+max((last[a, i] for a in range(i)
                             if sign*turn(p, a, i, j) > 0), default=0)
    return {(i, j): max(last[a, j] for a in range(i+1)
                         if a == i or sign*turn(p, a, i, j) > 0)
            for i, j in last}


def lift(groups, contacts, chain):
    """把公切线斜率递增的链还原为杯，指定两个最外端点。"""
    result = [groups[chain[0]][0]]
    for e in zip(chain, chain[1:]):
        for v in contacts[e]:
            if v != result[-1]:
                result.append(v)
    if result[-1] != groups[chain[-1]][-1]:
        result.append(groups[chain[-1]][-1])
    return result


def verify_group(p, groups, small=False):
    n = len(p)
    s = {(i, j): slope(p, i, j) for i, j in combinations(range(n), 2)}
    u, d = [lengths_at_endpoints(n, s, sign) for sign in (1, -1)]
    k = len(groups)
    contacts, slopes = order(p, groups)
    cups, caps = [lengths_at_endpoints(k, slopes, sign) for sign in (1, -1)]
    A, B = max(map(max, u))+1, max(map(max, d))+1
    C, D = max(map(max, cups))+1, max(map(max, caps))+1
    assert C <= A and D <= max(B, 2*B-3)
    for i, j in combinations(range(k), 2):
        assert cups[i][j] <= u[groups[i][0]][groups[j][-1]]
    if small:
        R = ranks(p, -1)
        for h in range(2, k+1):
            for seq in combinations(range(k), h):
                edges = list(zip(seq, seq[1:]))
                ts = [slopes[e] for e in edges]
                if ts == sorted(ts):
                    v = lift(groups, contacts, seq)
                    assert v == sorted(set(v)) and len(v) >= h
                    assert all(turn(p, *t) > 0 for t in combinations(v, 3))
                if ts == sorted(ts, reverse=True):
                    z = [R[contacts[e]] for e in edges]
                    assert z == sorted(z)
                    assert all(z.count(a) <= (1 if a in (1, B-1) else 2) for a in z)
    return A, B, C, D


def extremal(B):
    """原帽长 B，全部 2B-3 对点的下公切线连续成帽。"""
    if B < 3:
        raise ValueError('B 须至少为 3')
    scale = 1000*B
    p = []
    for i in range(B):
        x, y = scale*i, -120*i*i
        if i == 0:
            p.extend([(-1, 3), (0, 0)])
        else:
            p.extend([(x, y), (x+1, y+3)])
        if 1 <= i <= B-3:
            delta = 40 if i % 2 else 80
            p.extend([(x+3, y+delta), (x+scale-3, -120*(i+1)**2+delta)])
    return p, [(i, i+1) for i in range(0, len(p), 2)]


def splice(p, X, Y):
    """两条帽的杯标号逐项不增时，找一条保留旧字符串并插入一个标号的拼接。"""
    assert len(X) == len(Y) and X[-1] < Y[0]
    for i in range(len(X)):
        path = X[:i+1]+Y[i:]
        if all(turn(p, *path[t:t+3]) < 0 for t in range(len(path)-2)):
            return path, i
    raise ValueError('找不到拼接')


def word(r, path):
    return tuple(r[e] for e in zip(path, path[1:]))


def audit_ranks(p):
    n = len(p)
    r = ranks(p, 1)
    for i, j, k in combinations(range(n), 3):
        if turn(p, i, j, k) > 0:
            assert r[i, j] <= r[i, k] <= r[j, k] and r[i, j] < r[j, k]
    for a, b, c, d in combinations(range(n), 4):
        if min(turn(p, a, b, d), turn(p, a, c, d)) > 0:
            assert r[a, b] < r[c, d]
    count = same = 0
    for h in range(2, n//2+1):
        for v in combinations(range(n), h*2):
            X, Y = v[:h], v[h:]
            if not all(turn(p, *z[i:i+3]) < 0 for z in (X, Y) for i in range(h-2)):
                continue
            x, y = word(r, X), word(r, Y)
            if not all(a >= b for a, b in zip(x, y)):
                continue
            path, i = splice(p, X, Y)
            w = word(r, path)
            assert w[:i] == x[:i] and w[i+1:] == y[i:]
            same += int(x == y)
            count += 1
    return count, same


def test(top):
    rng = Random(30527)
    g = count = same = 0
    for n in range(6, 15):
        for _ in range(18):
            p = [(i, rng.randrange(10**8)) for i in range(n)]
            assert all(turn(p, *t) for t in combinations(range(n), 3))
            for sign in (1, -1):
                v = [(i, sign*y) for i, y in p]
                a, b = audit_ranks(v)
                count += a
                same += b
                for _ in range(3):
                    k = rng.randint(3, min(8, n))
                    ends = [0]+sorted(rng.sample(range(1, n), k-1))+[n]
                    groups = [tuple(range(i, j)) for i, j in zip(ends, ends[1:])]
                    verify_group(v, groups, True)
                    g += 1
    print(f'{g} partitions, {count} splices, {same} with identical labels.')
    for B in range(3, top+1):
        p, groups = extremal(B)
        assert all(turn(p, *t) for t in combinations(range(len(p)), 3))
        a, b, c, d = verify_group(p, groups, B <= 6)
        assert b == B and d == 2*B-3 and c == 2
    print(f'Sharp examples for B=3..{top}.')


def main():
    ap = ArgumentParser(description=__doc__)
    ap.add_argument('--test', action='store_true')
    ap.add_argument('--top', type=int, default=16)
    ap.add_argument('--make', type=int)
    args = ap.parse_args()
    if args.test:
        test(args.top)
    if args.make is not None:
        p, groups = extremal(args.make)
        print('group,x,y')
        for i, G in enumerate(groups):
            for j in G:
                print(i, *p[j], sep=',')
    if not args.test and args.make is None:
        ap.print_help()


if __name__ == '__main__':
    main()
