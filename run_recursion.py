"""Integer checks of the recursive bound in 逐层减少入边组数.md."""
from collections import defaultdict
from functools import cmp_to_key
from itertools import combinations
from math import comb
from random import Random

from convex_check import hull, lower_example, max_convex, turn
from hull_ranks import runs


def C(x, r):
    return comb(x, r) if x >= r else 0


def budget(k, t, a, b):
    return (sum(comb(a, j)*comb(b, j) for j in range(t+1))
            - C(a+b-k+1, 2*t))


def total(k, t):
    return (1 + sum(comb(k-1, j+1)*comb(k-2, j) for j in range(t+1))
            - C(k-2, 2*t+1))


def words(T, p):
    def cmp(a, b):
        u = turn(p, a, b)
        return -u if (a < p) == (b < p) else u
    order = sorted((a for a in T if a != p), key=cmp_to_key(cmp))
    return ''.join('L' if a < p else 'R' for a in order)


def incoming(T):
    return max((('R'+words(T,p)).count('RL') for p in T), default=0)


def lengths(T):
    # U[x,p] and D[x,p] are longest cup and cap lengths in T with LAST edge xp.
    U, D = {}, {}
    for j, p in enumerate(T):
        for i, x in enumerate(T[:j]):
            U[x,p] = 1+max([0]+[U[a,x] for a in T[:i] if turn(a,x,p) > 0])
            D[x,p] = 1+max([0]+[D[a,x] for a in T[:i] if turn(a,x,p) < 0])
    return U,D


def available(U, T, p, block):
    return max([0]+[U[x,p] for x in T if x < p
                    and all(turn(x,p,q) > 0 for q in block if q > p)])


def check_block(k, t, A, B, T, counts):
    assert t >= 1 and A >= 0 and B >= 0 and T
    U, D = lengths(T)
    assert max(U.values(), default=0) <= A
    assert max(D.values(), default=0) <= B
    assert incoming(T) <= t
    assert len(T) <= budget(k, t, A, B)
    counts[0] += 1
    if len(T) == 1:
        return
    if t == 1:
        pairs = set()
        for j, p in enumerate(T[1:], 1):
            i = max(U[a,p] for a in T[:j])
            l = max(D[a,p] for a in T[:j])
            # With one incoming block the extremal chains can start at T[0].
            assert i+l <= k and (i,l) not in pairs
            pairs.add((i,l))
        return
    groups = defaultdict(list)
    for j, p in enumerate(T[1:],1):
        b = max(D[a,p] for a in T[:j])
        groups[b].append(p)
    for b, Y in groups.items():
        sub = defaultdict(list)
        for p in Y:
            c = available(U, T, p, Y)
            assert 1 <= c <= A
            sub[c].append(p)
        for c, X in sub.items():
            for p,q in combinations(X,2):
                assert any(turn(p,q,r) < 0 for r in Y if r > q)
                assert any(turn(r,p,q) > 0 for r in T if r < p)
            counts[1] += len(X) > 1
            check_block(k, t-1, A-c, b-1, X, counts)


def audit(P, o, k, t, counts):
    # Order points via the angular projection from o.
    X = sorted((p for p in P if p != o), key=cmp_to_key(lambda a,b: -turn(o,a,b)))
    # Use exact rational projective coordinates for all subsequent tests.
    from ray_groups import project
    T, Z = project(P, o)
    assert X == Z
    U,_ = lengths(T)
    layer = defaultdict(list)
    for p in T:
        assert words(T, p).count('RL') <= t
        a = available(U, T, p, T)
        assert 0 <= a <= k-2
        layer[a].append(p)
    for a, Y in layer.items():
        check_block(k, t, k-2-a, k-2, Y, counts)
    assert len(P) <= total(k,t)


def main():
    for k in range(3,31):
        for t in range(1, k):
            assert total(k,t) == 1+sum(budget(k,t,a,k-2) for a in range(k-1))
            if t == 1:
                assert total(k,t) == 2+2*comb(k,3)
            for a in range(k-1):
                for b in range(k-1):
                    z = budget(k,t,a,b)
                    if t == 1:
                        assert z == 1+sum(min(b,k-i) for i in range(1,a+1))
                    elif a and b:
                        assert z == (budget(k,t,a-1,b)+budget(k,t,a,b-1)
                                     -budget(k,t,a-1,b-1)+budget(k,t-1,a-1,b-1))
                    else:
                        assert z == 1
    print('Formula checks: k = 3..30')
    P = list(enumerate([1,1,6,9,2,8,-18]))+[(3,540)]
    assert [len(runs(P,p)) for p in P] == [1,3,5,3,3,3,1,1]
    assert len(max_convex(P)) == 5
    assert not any(len(hull(Q)) == 6 for Q in combinations(P,6))
    from ray_groups import project
    T, Z = project(P, P[-1])
    assert Z == P[:-1]
    U,D = lengths(T)
    assert [available(U,T,p,T) for p in T[:6]] == [0]*6
    assert U[T[4],T[5]] == D[T[3],T[5]] == 3
    print('Eight-point obstruction checked.')
    cnt = [0,0]
    samples = 0
    for k in range(4,8):
        P = lower_example(k+1)
        for t in range(1,4):
            Q = [p for p in P if len(runs(P,p)) <= 2*t+1]
            for o in hull(P)[:2]:
                audit(Q,o,k,t,cnt)
                samples += 1
    g = Random(6102)
    for i in range(240):
        P = list(enumerate(g.sample(range(10**11), g.randrange(6,18))))
        t = 1+i%4
        Q = [p for p in P if len(runs(P,p)) <= 2*t+1]
        audit(Q, g.choice(hull(P)),len(max_convex(Q)),t,cnt)
        samples += 1
    print('Tests:', samples, 'blocks:', cnt[0], 'nontrivial subblocks:', cnt[1])


if __name__ == '__main__':
    main()
