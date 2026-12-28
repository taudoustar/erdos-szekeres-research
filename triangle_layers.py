"""Three ray groups and triangular hull, with separated rows. See 三角形凸包与三种边色.md.
Standard library only. Use --help for integer construction and CSV checks.
"""
from argparse import ArgumentParser
from collections import Counter
from csv import reader, writer
from itertools import combinations, permutations, product
from math import comb

from convex_check import hull, max_convex, turn
from ray_groups import project, ray_groups


def construction(k, c=None):
    """Return k+C(k,3) integer points, maximum convex size k, triangular hull."""
    if k < 3:
        raise ValueError('Need k >= 3')
    K = k-1
    M = 1000*K**3
    if c is None:
        c = K-1
    if not 1 <= c <= K-1:
        raise ValueError('Need 1 <= c <= k-2')

    def q(i,s,t):
        sign = 1 if i <= c else -1
        return (i*M*M + sign*(s*M+t),
                i*(K-i)*M*M + (s*s-10*K*s)*M + (t*t+10*K*t))

    P = [(-1,20*K*K*M*M),q(0,0,0)]
    for i in range(1,K):
        u,v = (i,K-i) if i <= c else (K-i,i)
        layer = [q(i,s,t) for s in range(1,u+1) for t in range(1,v+1)]
        if i != c:
            layer.append(q(i,0,0))
        P.extend(sorted(layer))
    P.append(q(K,0,0))
    assert len(P) == k+comb(k,3)
    return P


def word_test(a,b):
    """Negative turn at the middle point."""
    return a != 2 and b != 1


def frame(P,o):
    """Number finite points 0..N+1. The two end points are the other hull vertices."""
    if len(hull(P)) != 3:
        raise ValueError('Hull is not triangular')
    _,X = project(P,o)
    R = len(X)-1
    C = {}
    for i,j in combinations(range(R+1),2):
        if i == 0 or j == R:
            C[i,j] = 0
        else:
            a = turn(X[0],X[i],X[j]) > 0
            b = turn(X[i],X[j],X[R]) > 0
            assert not (a and b)
            C[i,j] = 1 if a else 2 if b else 0
    # Factorization of negative turns follows from the run condition.
    for i,j,t in combinations(range(R+1),3):
        assert (turn(X[i],X[j],X[t]) < 0) == word_test(C[i,j],C[j,t])
    return X,C


def groups(n,C):
    """Maximal consecutive runs of nonzero neighbor edges."""
    B = []
    for j in range(1,n+1):
        if j == 1 or C[j-1,j] == 0:
            B.append([])
        B[-1].append(j)
    level = {x:t for t,S in enumerate(B) for x in S}
    if any((level[i] == level[j]) != (C[i,j] != 0)
           for i,j in combinations(range(1,n+1),2)):
        return None
    return B


def row(S,C):
    """Lengths include the point itself. A pair with color 1 is an inversion."""
    first = {p:1 for p in S}
    second = {p:1 for p in S}
    has1,has2 = set(),set()
    for i,j in combinations(S,2):
        if C[i,j] == 1:
            second[j] = max(second[j],second[i]+1)
            has1.add(i)
        else:
            assert C[i,j] == 2
            has2.add(j)
    for i,j in reversed(list(combinations(S,2))):
        if C[i,j] == 2:
            first[i] = max(first[i],first[j]+1)
    a = max(first[p]+int(p in has1) for p in S)-1
    b = max(second[p]+int(p in has2) for p in S)-1
    solo = set(S)-has1-has2
    assert len(solo) == 1
    pairs = {(first[p],second[p]) for p in S if p not in solo}
    assert len(pairs) == len(S)-1
    assert all(1 <= x <= a and 1 <= y <= b for x,y in pairs)
    assert len(S) <= a*b+1
    alpha,beta = max(first.values()),max(second.values())
    assert len(S) <= alpha*beta
    return a,b,alpha,beta


def reserve(K,weights):
    """Assign disjoint consecutive slots, left to right. K = k-1."""
    r = len(weights)
    assert r <= K-1
    for i,(a,b) in enumerate(weights,1):
        assert 0 <= a <= K-1-r+i and 0 <= b <= K-i
        for j,(_,d) in enumerate(weights[i:],i+1):
            assert a+d+j-i <= K
    right = 0
    out = []
    for i,(a,b) in enumerate(weights,1):
        old = right
        right = max(right+1,a)
        left = min(right,K-b)
        assert old < left <= right < K
        assert a*b <= sum(t*(K-t) for t in range(left,right+1))
        if a+b > K:
            assert (left,right) == (K-b,a)
        else:
            assert a <= left == right <= K-b
        out.append((left,right))
    return out


def verify(P,o,k):
    X,C = frame(P,o)
    S = groups(len(X)-2,C)
    if S is None:
        return None
    ranks = [row(T,C) for T in S]
    weights = [(a,b) for a,b,_,_ in ranks]
    K = k-1
    slots = reserve(K,weights)
    assert sum(a*b for a,b in weights) <= comb(k,3)
    left = 1
    for a,b,alpha,beta in ranks:
        assert left+beta <= K
        left = alpha
    assert left+1 <= K
    if len(S) == K-1:
        assert all(a <= i and b <= K-i for i,(a,b) in enumerate(weights,1))
        assert any(len(T) <= i*(K-i) for i,T in enumerate(S,1))
    assert len(P) <= k+comb(k,3)
    if len(P) == k+comb(k,3):
        assert len(S) == K-1
        c, = [i for i,T in enumerate(S,1) if len(T) == i*(K-i)]
        for i,(T,(a,b,alpha,beta)) in enumerate(zip(S,ranks),1):
            assert len(T) == i*(K-i)+int(i != c)
            assert (alpha,beta) == (i+int(i<c),K-i+int(i>c))
            if i != c:
                assert (a,b) == (i,K-i)
    return [(len(T),*w,*lr) for T,w,lr in zip(S,ranks,slots)]


def small_tests():
    count = 0
    for n in range(1,9):
        for perm in permutations(range(n)):
            C = {(i,j):1 if perm[i] > perm[j] else 2 for i,j in combinations(range(n),2)}
            row(list(range(n)),C)
            count += 1
    print('Within-row permutations:',count)
    count = 0
    for K in range(2,10):
        for r in range(1,K):
            def extend(prior):
                i = len(prior)+1
                if i > r:
                    reserve(K,prior)
                    return 1
                bmax = min([K-i]+[K-a-(i-h) for h,(a,_) in enumerate(prior,1)])
                return sum(extend(prior+[(a,b)]) for a,b in product(range(K-r+i),range(bmax+1)))
            if K <= 6 or r <= 2:
                count += extend([])
    print('Slot tests:',count)


def tests():
    small_tests()
    example = [(-1,500),(0,0),(3,5),(5,10),(7,5),(10,0)]
    assert Counter(ray_groups(example,p) for p in example) == {1:3,3:3}
    for o in hull(example):
        _,C = frame(example,o)
        assert (C[1,2],C[2,3],C[1,3]) == (1,2,0)
        assert groups(3,C) is None
    for k in range(3,11):
        for c in range(1,k-1):
            P = construction(k,c)
            assert len(hull(P)) == 3
            assert len(max_convex(P)) == k
            assert Counter(ray_groups(P,p) for p in P) == {1:3,3:len(P)-3}
            S = verify(P,P[0],k)
            assert S is not None and len(S) == k-2
            assert [s[0] for s in S] == [i*(k-1-i)+int(i!=c) for i in range(1,k-1)]
            if k <= 5:
                assert all(len(hull(T)) < k+1 for T in combinations(P,k+1))
        print('k =',k,'N =',len(P),'choices of c =',k-2,flush=True)


def main():
    ap = ArgumentParser(description=__doc__)
    ap.add_argument('--load',help='CSV of integer points. Header x,y is optional')
    ap.add_argument('--k',type=int,help='Construct the equality example with maximum convex size k')
    ap.add_argument('--c',type=int,help='Index of the row without an extra point, default k-2')
    ap.add_argument('--save',help='Write the generated example to a CSV file')
    args = ap.parse_args()
    if args.k is not None and args.load:
        ap.error('Choose one of --k and --load')
    if args.save and args.k is None:
        ap.error('--save needs --k')
    if args.c is not None and (args.k is None or not 1 <= args.c <= args.k-2):
        ap.error('--c needs --k and must be between 1 and k-2')
    if args.k is not None:
        if args.k < 3:
            ap.error('Need k >= 3')
        P = construction(args.k,args.c)
        if args.save:
            with open(args.save,'w',encoding='utf-8',newline='') as f:
                w = writer(f)
                w.writerow(['x','y'])
                w.writerows(P)
    elif args.load:
        with open(args.load,encoding='utf-8-sig',newline='') as f:
            P = [(int(x),int(y)) for x,y in reader(f)
                 if (x.strip().lower(),y.strip().lower()) != ('x','y')]
    else:
        tests()
        return
    if len(hull(P)) != 3:
        ap.error('A triangle is required as the hull')
    k = len(max_convex(P))
    if args.k is not None:
        assert k == args.k
    G = Counter(ray_groups(P,p) for p in P)
    print('N =',len(P),'k =',k,'runs =',dict(G))
    if set(G)-{1,3}:
        ap.error('Some points have more than three groups')
    for o in hull(P):
        S = verify(P,o,k)
        if S is not None:
            print('Origin row',P.index(o)+1,'(first data row = 1)')
            print('size,a,b,alpha,beta,first_slot,last_slot')
            for line in S:
                print(*line,sep=',')
            return
    print('The three projections fail the row test. No conclusion from this test.')


if __name__ == '__main__':
    main()
