"""Rank assignment and two sharp families for 凸包边与三组内点.md.

Only the Python standard library and the other modules from this folder
are required. Point numbers in the optional CSV report start at 1.
"""
from collections import Counter, defaultdict
from itertools import combinations
from math import comb
from random import Random
from argparse import ArgumentParser
import csv

from convex_check import hull, max_convex, lower_example, turn
from cyclic_labels import lengths
from ray_groups import project, ray_groups


def bound(h,t,s):
    """Maximum claimed for the number of interior points with three groups."""
    assert h >= 3 and 0 <= s <= t
    return comb(h,3) + t*comb(h-1,2) + (h-2)*s*(2*t+3-s)//2


def two_sides(h,k):
    """Both edges short. Retain the last h-1 finite layers and the apex."""
    if k < h or h < 3:
        raise ValueError('Need 3 <= h <= k')
    base = lower_example(k+1)
    X = [p for p in base if ray_groups(base,p) <= 3]
    o = X[0]
    _,Y = project(X,o)
    H = set(hull(X))
    heads = [i for i,p in enumerate(Y) if p in H]
    return [o]+Y[heads[k-h]:]


def one_side(k,s):
    """Triangular hull. The two specified edge maxima are 3 and 3+s."""
    if k < 3 or not 0 <= s <= k-3:
        raise ValueError('Need k >= 3 and 0 <= s <= k-3')
    K = k-1
    M = 1000*K**3
    def q(i,u):
        return i*M+u, i*(K-i)*M+u*u-10*K*u
    P = [(-1,20*K*K*M),q(0,0)]
    for i in range(1,K):
        P.extend(q(i,u) for u in range(min(i,s)+1))
    return P+[q(K,0)]


def assign(P,o,k=None,flip=False,Uinfo=None):
    """Return (h,t,s,assignment) or None if the first edge fails the hypothesis."""
    if Uinfo is None:
        Q,X = project(P,o)
        if flip:
            Q,X = [(-x,y) for x,y in reversed(Q)], X[::-1]
        U,_,_ = lengths(Q)
    else:
        Q,X,U = Uinfo
    H = set(hull(P))
    m = len(H)-1
    k = k if k is not None else len(max_convex(P))
    t = k-m-1
    # H_1,...,H_m indexed among the finite points. Index 0 is unused.
    r = [-1]+[i for i,p in enumerate(X) if p in H]
    if max(U[0])+2 > m+1:
        return None
    s = max(row[-1] for row in U)+2-(m+1)
    assert 0 <= s <= t
    assert all(U[r[a]][r[b]] == b-a for a,b in combinations(range(1,m+1),2))
    I,J,cols = {},{},defaultdict(list)
    for p,point in enumerate(X):
        if ray_groups(P,point) != 3:
            continue
        pairs = [(i,j) for i in range(p) for j in range(p+1,len(X))
                 if turn(Q[i],Q[p],Q[j]) < 0]
        I[p],J[p] = {i for i,j in pairs},{j for i,j in pairs}
        assert pairs and len(pairs) == len(I[p])*len(J[p])
        e = sum(x<p for x in r[1:])
        u = 1
        for _ in range(e):
            b = u+U[r[u]][p]
            assert e < b <= m
            a = b-U[p][r[b]]
            assert 1-s <= a <= e and u <= max(a,1)
            if max(a,1) == u:
                break
            u = a
        else:
            raise AssertionError('No fixed point')
        assert u == max(a,1) and r[u] in I[p] and r[b] in J[p]
        assert U[r[u]][p] == b-u and U[p][r[b]] == b-a
        cols[a,b].append(p)

    result,used = {},set()
    for (a,b),S in sorted(cols.items()):
        for p,q in combinations(S,2):
            assert q in J[p] and p in I[q] and I[p] <= I[q] and J[q] <= J[p]
        for c in range(b+1,m+1):
            if cols.get((b,c)):
                q = cols[b,c][0]
                assert q in J[S[-1]] or S[-1] in I[q]
        left,right = [],[]
        z = 2*k
        for i,p in enumerate(S):
            u = a
            if a > 0:
                u = min([a]+[v for v in range(1-s,a)
                          if (v>0 and r[v] in I[p]) or
                          (cols.get((v,a)) and cols[v,a][-1] in I[p])])
            v = max([b]+[w for w in range(b+1,m+1) if r[w] in J[p] or
                         (cols.get((b,w)) and cols[b,w][0] in J[p])])
            left.append(u)
            right.append(v)
            if i:
                assert left[i-1] >= u and right[i-1] >= v
            for j in range(i+1):
                assert i-j+1 <= k-1-(v-left[j])+int(a<=0)
            z = min(z-1,k+u-1+int(a<=0))
            assert v < z <= k+u-1+int(a<=0)
            # Keep signed representatives 1-s,...,k-s.
            w = (z+s-1)%k+1-s
            assert b < w <= k-s or 1-s <= w < u or w == a <= 0
            tag = tuple(sorted((a,b,w)))
            assert tag not in used
            used.add(tag)
            result[X[p]] = tag
    assert len(result) == sum(ray_groups(P,p)==3 for p in P)
    assert len(used) <= bound(m+1,t,s)
    return m+1,t,s,result


def edge_sizes(P,k,exhaustive):
    """Cross-check both edge maxima, optionally by enumerating subsets."""
    H = hull(P)
    seen = {}
    for o in H:
        Q,X = project(P,o)
        U,_,_ = lengths(Q)
        for v,d in ((X[0],max(U[0])+2),(X[-1],max(w[-1] for w in U)+2)):
            key = frozenset((o,v))
            if key in seen:
                assert d == seen[key]
            seen[key] = d
    if exhaustive:
        base = dict.fromkeys(seen,2)
        for r in range(3,k+1):
            for S in combinations(P,r):
                if len(hull(S)) == r:
                    for key in base:
                        if key.issubset(S):
                            base[key] = r
        assert base == seen
    return seen


def test():
    m1=m2=0
    for k in range(3,10):
        for h in range(3,k+1):
            P = two_sides(h,k)
            assert len(P) == h+bound(h,k-h,0)
            assert len(hull(P)) == h and len(max_convex(P)) == k
            for flip in (False,True):
                a,t,s,D = assign(P,P[0],k,flip)
                assert (a,t,s,len(D)) == (h,k-h,0,len(P)-h)
            m1 += 1
        for s in range(k-2):
            P = one_side(k,s)
            assert len(P) == 3+bound(3,k-3,s)
            assert len(hull(P)) == 3 and len(max_convex(P)) == k
            h,t,d,D = assign(P,P[0],k)
            assert (h,t,d,len(D)) == (3,k-3,s,len(P)-3)
            m2 += 1
    print('Equality families',m1,m2,flush=True)
    rng = Random(509263)
    checks=extended=repeated=0
    hist=Counter()
    for it in range(400):
        P = []
        while len(P) < 5+it%9:
            p = rng.randrange(200),rng.randrange(200)
            if p not in P and all(turn(x,y,p) for x,y in combinations(P,2)):
                P.append(p)
        k = len(max_convex(P))
        H = hull(P)
        M = edge_sizes(P,k,it<45)
        for o in H:
            for flip in (False,True):
                z = assign(P,o,k,flip)
                _,X = project(P,o)
                e = X[-1] if flip else X[0]
                assert (z is None) == (M[frozenset((o,e))]>len(H))
                if z is None:
                    continue
                h,t,s,F = z
                hist[t,s] += 1
                checks += 1
                extended += any(i<=0 for i,j,l in F.values())
                repeated += sum(len(set(tag))==2 for tag in F.values())
    print('Checks',checks,'using labels <= 0',extended,'repetitions',repeated)
    print('By (t,s)',sorted(hist.items()))


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--load',help='Integer CSV, optional x,y header')
    parser.add_argument('--both',nargs=2,type=int,metavar=('H','K'))
    parser.add_argument('--tri',nargs=2,type=int,metavar=('K','S'))
    parser.add_argument('--save',help='Write generated integer CSV')
    a = parser.parse_args()
    if sum(v is not None for v in (a.load,a.both,a.tri))>1:
        parser.error('Choose one input mode')
    if a.save and not (a.both or a.tri):
        parser.error('--save needs --both or --tri')
    if a.both:
        P = two_sides(*a.both)
    elif a.tri:
        P = one_side(*a.tri)
    elif a.load:
        with open(a.load,encoding='utf-8-sig') as f:
            P = [(int(x),int(y)) for x,y in csv.reader(f)
                 if (x.strip().lower(),y.strip().lower())!=('x','y')]
    else:
        test()
        return
    if a.save:
        with open(a.save,'w',encoding='utf8',newline='') as f:
            w = csv.writer(f)
            w.writerow(['x','y'])
            w.writerows(P)
    k = len(max_convex(P))
    H = hull(P)
    print('N',len(P),'k',k,'h',len(H),'groups',dict(Counter(ray_groups(P,p) for p in P)))
    for o in H:
        for flip in (False,True):
            z = assign(P,o,k,flip)
            if z is None:
                continue
            h,t,s,D = z
            print('Origin, reflected',P.index(o)+1,flip,'t,s',t,s,
                  'inner count',len(D),'bound',bound(h,t,s))
            for p,tag in D.items():
                print(P.index(p)+1,*tag)
            return
    print('No hull edge satisfies the hypothesis.')


if __name__ == '__main__':
    main()
