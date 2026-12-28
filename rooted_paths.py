"""Exact computations for 指定顶点与奇数子集.md and 格路离开竖线的高度.md.
Python 3.10+, no third-party packages. Run without arguments for self-tests.
"""
from argparse import ArgumentParser
from collections import Counter
import csv
from itertools import combinations, product
from math import comb
from random import Random

from convex_check import hull, lower_example, max_convex, turn
from cyclic_labels import constraints, lengths
from odd_boxes import encode as boxes
from ray_groups import changes, project, ray_groups


HIGH = [(1,1),(3,17),(3,18),(5,16),(6,12),(8,11),(18,7)]
LOW = [(241,271),(243,164),(190,4),(218,109),(270,102),(204,246),
       (225,137),(250,152)]
NO_BOX = [(284,27),(1,43),(183,86),(70,9),(257,165),(244,268),
          (173,80),(153,37),(255,288)]


def bound(k,m,s=None):
    if s is None:
        return 1+sum(comb(k-1,i) for i in range(m))
    return 1+sum(comb(y-1,j)*comb(k-y,j) for y in range(1,m+1)
                 for j in range(min(s,y-1,k-y)+1))


def example(k,m,s=None):
    """The first point is o. Keep layer zero, then the last m layers."""
    if not 2 <= m < k:
        raise ValueError("Need 2 <= m < k")
    K = k-1
    W = sorted(range(1<<K),key=lambda w:-w.bit_count())
    P = []
    for w,p in zip(W,lower_example(k+1)):
        if w.bit_count() < m or w == (1<<K)-1:
            j = (w & ~(w>>1) & ((1<<(K-1))-1)).bit_count()
            if s is None or j <= s:
                P.append(p)
    assert len(P)==bound(k,m,s)
    return P


def potentials(U,D,k):
    """Least solution or None. A[0:n], B[0:n] are indexed by the finite points."""
    n = len(U)
    L = [max(row[j] for row in U)+1 for j in range(n)]
    V = [None]*n + L
    C = list(constraints(U,D,k,[0]*n,[0]*n))
    for _ in range(2*n):
        changed = False
        for i,j,w in C:
            if V[i] is not None and (V[j] is None or V[j] < V[i]+w):
                V[j] = V[i]+w
                changed = True
        if not changed:
            break
    else:
        return None
    A,B = V[:n],V[n:]
    if max(B) >= k:
        return None
    assert all(V[j] >= V[i]+w for i,j,w in C)
    for i in range(n):
        assert A[i] == max(B[j]+D[i][j]-k for j in range(i,n))
        assert B[i] == max(max(1,A[j])+U[j][i] for j in range(i+1))
    return A,B


def median_code(w):
    """Encode a word beginning with 1 by its count of ones and the 01 corners."""
    assert w[0] == 1
    y = sum(w)
    lower,upper = [],[]
    a = 1
    for t in range(1,len(w)):
        if w[t-1] == 0 and w[t] == 1:
            lower.append(a)
            upper.append(y+t-a)
        a += w[t]
    S = tuple(lower+[y]+upper)
    assert S == tuple(sorted(set(S))) and 1 <= S[0] <= S[-1] <= len(w)
    assert len(S) == changes(w)
    return S


def from_code(k,S):
    y = S[len(S)//2]
    x = z = 0
    w = []
    for u,v in zip(S[:len(S)//2]+(y,),S[len(S)//2+1:]+(k,)):
        w.extend([1]*(u-x)+[0]*(v-y-z))
        x,z = u,v-y
    assert len(w)==k and sum(w)==y
    return w


def sweep(A,B,E,k):
    F = [max(a,1) for a in A]
    G = B.copy()
    paths = [[1]*(f-a) for a,f in zip(A,F)]
    for group in E:
        for i,j in group:
            paths[j] += [1]*max(0,F[i]+1-F[j])
            paths[i] += [0]*max(0,G[j]+1-G[i])
            F[j] = max(F[j],F[i]+1)
            G[i] = max(G[i],G[j]+1)
            assert F[i] < F[j] and G[i] > G[j]
    assert F == B and G == [a+k for a in A]
    for a,b,w in zip(A,B,paths):
        assert len(w) == k
        # Begin one period before (a,b), at (b-k,a).
        x,y = b-k,a
        double = [1-t for t in w]+w
        for j,t in enumerate(double):
            if x == 0 and t:
                break
            x += t
            y += 1-t
        else:
            raise AssertionError("No exit on x=0")
        word = (double+double)[j:j+k]
        assert max(a,1) <= y <= b and sum(word)==y
        S = median_code(word)
        assert from_code(k,S)==word and changes(word)==changes(w)
        yield y,S


def axis(P,o,k,groups=None,other=False):
    Q,X = project(P,o)
    if other:
        Q,X = [(-x,y) for x,y in reversed(Q)], X[::-1]
    U,D,E = lengths(Q)
    m = 1+max(map(max,U))
    assert m < k
    labels = potentials(U,D,k)
    if labels is None:
        return m,None
    A,B = labels
    data = list(sweep(A,B,E,k))
    rho = max(y for y,_ in data)
    codes = {o:(k,)}
    for p,(y,S) in zip(X,data):
        assert len(S) <= (groups[p] if groups is not None else ray_groups(P,p))
        assert S[len(S)//2] == y <= rho
        codes[p] = S
    assert len(P) == len(codes) == len(set(codes.values()))
    return m,(rho,max(B),codes)


def show(P,o):
    k = len(max_convex(P))
    groups = {p:ray_groups(P,p) for p in P}
    m,z = axis(P,o,k,groups)
    print('size, k, m, hull',len(P),k,m,len(hull(P)))
    print('groups',dict(sorted(Counter(groups.values()).items())))
    print('M_s, B_s',[(sum(d<=2*s+1 for d in groups.values()),bound(k,m,s))
                       for s in range(1+max(groups.values())//2)])
    if z is None:
        print('No feasible labels at this k.')
        return
    rho,mu,codes = z
    print('rho, mu',rho,mu)
    print('index, groups, odd subset')
    for i,p in enumerate(P,1):
        print(i,groups[p],codes[p])

def selftest():
    checked = 0
    for k in range(2,15):
        seen = set()
        for w in product((0,1),repeat=k-1):
            w = [1,*w]
            S = median_code(w)
            assert from_code(k,S)==w
            seen.add(S)
        assert len(seen)==2**(k-1)
        for m in range(1,k):
            for s in range(k//2+1):
                assert 1+sum(len(S)<=2*s+1 and S[len(S)//2]<=m for S in seen)==bound(k,m,s)
        checked += len(seen)
    print('Words',checked)
    num = 0
    for k in range(3,9):
        for m in range(2,k):
            for s in [None,1]:
                P = example(k,m,s)
                assert len(max_convex(P))==k and len(hull(P))==m+1
                groups = {p:ray_groups(P,p) for p in P}
                if s is not None:
                    assert max(groups.values())<=2*s+1
                for j in range(k):
                    target = bound(k,m,j if s is None else min(s,j))
                    assert sum(d<=2*j+1 for d in groups.values())==target
                for rev in [False,True]:
                    m1,z = axis(P,P[0],k,groups,rev)
                    assert m==m1 and z is not None and z[:2] == (m,m)
                num += 1
    print('Parameter triples',num)
    for P,(m0,rho,mu) in [(HIGH,(3,4,4)),(LOW,(4,3,4)),(NO_BOX,(3,3,3))]:
        assert len(max_convex(P))==5
        m,z = axis(P,P[0],5)
        assert m==m0 and z[:2]==(rho,mu)
    assert boxes(NO_BOX,NO_BOX[0],5,compressed=True) is None
    print('Exceptional samples passed')
    R = Random(38115)
    outcomes = Counter()
    for it in range(500):
        P = []
        while len(P)<5+it%11:
            x = R.randrange(300),R.randrange(300)
            if x not in P and all(turn(a,b,x) for a,b in combinations(P,2)):
                P.append(x)
        k = len(max_convex(P))
        groups = {p:ray_groups(P,p) for p in P}
        for o in hull(P):
            m,z = axis(P,o,k,groups)
            m1,z1 = axis(P,o,k,groups,True)
            assert m==m1 and (z is None)==(z1 is None)
            if z:
                assert z[1]==z1[1]
            if it<35:
                v = max(j for j in range(3,len(P)+1) for S in combinations(P,j)
                        if o in S and len(hull(S))==j)
                assert v==m+1
            for s in range(k):
                assert sum(d<=2*s+1 for d in groups.values()) <= bound(k,m,s)
            for z0 in (z,z1):
                if z0 is None:
                    outcomes['infeasible'] += 1
                    continue
                rho,mu,codes = z0
                outcomes[mu-m,rho-m] += 1
                for s in range(k):
                    assert sum(d<=2*s+1 for d in groups.values()) <= bound(k,rho,s)
    print('Random projections in both orientations',sum(outcomes.values()),outcomes)


def main():
    parser = ArgumentParser(description=__doc__)
    inputs = parser.add_mutually_exclusive_group()
    inputs.add_argument('--example',nargs=2,type=int,metavar=('K','M'))
    inputs.add_argument('--load',help='CSV file with integer coordinates; optional x,y header')
    parser.add_argument('--origin',type=int,default=1,help='Index of hull vertex (default 1)')
    parser.add_argument('--save',help='Save generated example')
    parser.add_argument('--cut',type=int,help='Keep at most 2*CUT+1 ray groups, CUT >= 1')
    arg = parser.parse_args()
    if not arg.example and (arg.save or arg.cut is not None):
        parser.error('--save and --cut require --example')
    if arg.example:
        if arg.cut is not None and arg.cut<1:
            parser.error('--cut must be positive')
        P = example(*arg.example,arg.cut)
        if arg.save:
            with open(arg.save,'w',newline='',encoding='utf-8') as f:
                w = csv.writer(f)
                w.writerow(('x','y'))
                w.writerows(P)
    elif arg.load:
        with open(arg.load,encoding='utf-8-sig') as f:
            P = [(int(x),int(y)) for x,y in csv.reader(f)
                 if (x.strip().lower(),y.strip().lower())!=('x','y')]
    else:
        selftest()
        return
    if not 1<=arg.origin<=len(P) or P[arg.origin-1] not in hull(P) or len(P)<3:
        parser.error('Need at least three points and an origin on the hull')
    show(P,P[arg.origin-1])


if __name__ == '__main__':
    main()


