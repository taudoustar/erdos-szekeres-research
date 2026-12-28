"""Dyadic rectangle construction for 五点帽的矩形分割.md, Python 3.10+.

A block range is half-open and zero based. A Demand stores the two points
of the start (A,L) and end (a,b), in that order. These four labels are
integer positions, not block numbers. Synthetic demands need only obey
the comparison in section 2. Neither planarity nor geometric realizability
of such input is assumed.
"""
from argparse import ArgumentParser
from collections import Counter
from itertools import combinations, combinations_with_replacement, product
from math import comb
from random import Random
from typing import NamedTuple


class Demand(NamedTuple):
    A: int
    L: int
    a: int
    b: int

    @property
    def alpha(self):
        return self.a<=self.A+1

    def cells(self, w):
        return tuple(x//w for x in self)


def power(r):
    assert r>=2 and r&(r-1)==0
    return r.bit_length()-1


def bound(p):
    return 1+2*p*(p+2)*(p+1)**2


def price(m,q,r):
    assert q in (1,2) and r*q<=m-q
    p = power(r)
    R = min(r,bound(p))
    n,e = divmod(m-q,r)
    K = n+int(e>0)+q
    initial = 4*q*q*(r+1)*m+2*q*m*r+4*q*m*K
    edges = 4*q*K*K*r*R+24*q*q*K*r*r*R
    blind = q*((r-e)*comb(n-q+1,2)+e*comb(n-q+2,2))
    shift = q*min(2*R,r)
    # The full panel and the offset estimate are both upper bounds.
    fee = r*m*min(K,comb(shift+2,2))
    return comb(m+2-q,3)+initial+edges+blind+fee


def best(m,q):
    if q not in (1,2) or m<3*q:
        raise ValueError('Choose q=1 or 2, m >= 3q.')
    return min((price(m,q,1<<p),1<<p) for p in range(1,((m-q)//q).bit_length()))


def compare(V,W,w):
    if not V.alpha:
        V,W = W,V
    if not V.alpha or W.alpha:
        return True
    A,L,a,b = V.cells(w)
    X,T,x,t = W.cells(w)
    if max(A,a,X,x)>=min(L,b,T,t):
        return True
    return V.A>W.A or V.b>W.b


def split(H):
    a,b = H
    assert a<b and (b-a)&(b-a-1)==0
    m = (a+b)//2
    return (a,m),(m,b)


def length(H):
    return H[1]-H[0]


def inside(x,H):
    return H[0]<=x<H[1]


def parts(H,k):
    """A dyadic interval cut down to a single distinguished cell."""
    assert inside(k,H)
    if length(H)==1:
        return [H]
    L,U = split(H)
    return parts(L,k)+[U] if inside(k,L) else [L]+parts(U,k)


def dyadic(H,T):
    """Maximal dyadic intervals of T inside the dyadic root H."""
    if H[1]<=T[0] or T[1]<=H[0]:
        return []
    if T[0]<=H[0] and H[1]<=T[1]:
        return [H]
    L,U = split(H)
    return dyadic(L,T)+dyadic(U,T)


def mono_tiles(X,Y,t):
    """F(i,j) = (j>=t[i]) is nondecreasing in each axis."""
    if not length(X) or not length(Y):
        return
    lo,hi = Y
    if t[X[0]]<=lo or t[X[1]-1]>=hi:
        yield X,Y,int(t[X[0]]<=lo)
        return
    if length(X)==1:
        v = t[X[0]]
        yield X,(lo,v),0
        yield X,(v,hi),1
        return
    L,U = split(X)
    v = min(hi,max(lo,t[L[1]-1]))
    if v>lo:
        yield L,(lo,v),0
        yield from mono_tiles(U,(lo,v),t)
    if v<hi:
        yield U,(v,hi),1
        yield from mono_tiles(L,(v,hi),t)


def rectangles(I,raw,w,p,stats):
    """Positive quadrant cells, before the two deletions."""
    if length(I)==1:
        return
    A,B = split(I)
    across,left,right = [],[],[]
    for d in raw:
        x,y,u,v = d.cells(w)
        if inside(x,A) and inside(u,A) and inside(y,B) and inside(v,B):
            across.append(d)
        if all(inside(t,A) for t in (x,y,u,v)):
            left.append(d)
        elif all(inside(t,B) for t in (x,y,u,v)):
            right.append(d)
    low = {i:B[1] for i in range(*A)}
    for d in across:
        if d.alpha:
            low[d.A//w] = min(low[d.A//w],d.b//w)
    for i in range(A[0]+1,A[1]):
        low[i] = min(low[i],low[i-1])
    for X,T,sign in mono_tiles(A,B,low):
        intervals = dyadic(B,T)
        assert sum(map(length,intervals))==length(T)
        assert len(intervals)<=2*(p+1)
        for Y in intervals:
            for i,j in product(range(*X),range(*Y)):
                assert (j>=low[i])==sign
            stats['initial'] += 1
            yield (X,Y),sign
    yield from rectangles(A,left,w,p,stats)
    yield from rectangles(B,right,w,p,stats)


def make_map(r,tiles):
    table = {}
    for X,Y in tiles:
        for T in (X,Y):
            k = length(T)
            assert k>0 and k&(k-1)==0 and T[0]%k==0
        assert X[1]<=Y[0]
        for i,j in product(range(*X),range(*Y)):
            assert (i,j) not in table
            table[i,j] = (X,Y)
            table[j,i] = (Y,X)
    for i in range(r):
        table[i,i] = ((i,i+1),(i,i+1))
    assert len(table)==r*r
    return table


def groups(raw,w,table):
    G = {}
    for d in raw:
        x,y,u,v = d.cells(w)
        role = table[x,y]
        if role==table[u,v]:
            G.setdefault(role,[]).append(d)
    return G


def del_edges(raw,w,table,special):
    out = []
    for d in raw:
        x,y,u,v = d.cells(w)
        if x==special.get(table[x,y],(None,None))[0]:
            continue
        if v==special.get(table[u,v],(None,None))[1]:
            continue
        out.append(d)
    return out


def order(tbl,groups):
    ans = {}
    for B,g in groups.items():
        val = {d.alpha for d in g}
        assert len(val)==1
        ans[B] = 1 if g[0].alpha else -1
    return {(i,j):ans.get(tbl[i,j],0) for i,j in tbl if i<j}


def path_dp(r,tbl):
    """Exact longest moving path by the last tile and the outgoing y value."""
    height = {}
    in_edges = [[] for _ in range(r+1)]
    for X,Y in set(tbl.values()):
        in_edges[X[0]].append((X,Y))
    pre = [[None]*r for _ in range(r+1)]
    pre[0] = [0]*r
    for a in range(r):
        for X,Y in in_edges[a]:
            p = max(pre[a][j] for j in range(*Y))
            height[X,Y] = p
            for j in range(*Y):
                assert pre[X[1]][j] is None
                pre[X[1]][j] = p+1
    return max(pre[r]),height


class Map:
    def __init__(self,r,raw=(),w=4,stats=None,check=True):
        p = power(r)
        if stats is None:
            stats = Counter()
        if check:
            for d in raw:
                assert 0<=min(d) and max(d)<r*w
                assert max(d.A,d.a)//w<min(d.b,d.L)//w
                assert d.alpha!=(d.b<=d.L+1)
            assert all(compare(d,e,w) for d,e in combinations(raw,2))
        root = (0,r)
        tiles = dict(rectangles(root,raw,w,p,stats))
        T = make_map(r,tiles)
        stats['input_demands'] += len(raw)
        assert sum(length(X)+length(Y) for X,Y in tiles)<=2*r*bound(p)
        V = del_edges(raw,w,T,{(X,Y):(X[0],Y[0]) for X,Y in tiles})
        G = groups(V,w,T)
        stats['after_first'] += len(V)
        special = {}
        for R,g in G.items():
            assert all(d.alpha==tiles[R] for d in g)
            choose = min if tiles[R] else max
            special[R] = (choose(d.A for d in g)//w,choose(d.b for d in g)//w)
        W = del_edges(V,w,T,special)
        stats['after_second'] += len(W)
        out = []
        for X,Y in tiles:
            if (X,Y) in special:
                i,j = special[X,Y]
                C,D = parts(X,i),parts(Y,j)
                assert max(len(C),len(D))<=p+1
                out.extend(product(C,D))
            else:
                out.append((X,Y))
        self.r = r
        self.lookup = make_map(r,out)
        self.sign = {}
        for T0,g in groups(W,w,self.lookup).items():
            X,Y = T0
            B = T[X[0],Y[0]]
            i,j = special[B]
            if g[0].alpha:
                assert i<X[0] and j<Y[0]
            else:
                assert i>=X[1] and j>=Y[1]
            assert all(d.alpha==g[0].alpha for d in g)
            self.sign[T0] = 1 if g[0].alpha else -1
        self.height,self.scores = path_dp(r,self.lookup)
        self.limit = min(2*self.height,r)
        assert self.height<=bound(p)
        stats['max_path'] = max(stats['max_path'],self.height)
        stats['trees'] += 1
        stats['arrows'] += len(self.sign)
        stats['final_tiles'] += len(out)
        if check:
            A = order(T,G)
            stats['initial_cycles'] += sum((A[i,j],A[i,k],A[j,k]) in
                ((1,-1,1),(-1,1,-1)) for i,j,k in combinations(range(r),3))
            self.verify(stats)

    def box(self,t):
        return tuple(min((self.lookup[x,y][0] for j,y in enumerate(t) if j!=i),key=length)
                     for i,x in enumerate(t))

    def tile(self,D,E):
        return self.lookup[D[0],E[0]]

    def value(self,i,j):
        return self.sign.get(self.lookup[i,j],0)

    def verify(self,stats):
        r = self.r
        P = bound(power(r))
        leaves = set()
        for i,j,k in combinations_with_replacement(range(r),3):
            t = i,j,k
            B = self.box(t)
            leaves.add(B)
            assert all(inside(x,H) for x,H in zip(t,B))
            for a,b in combinations(range(3),2):
                assert self.lookup[t[a],t[b]]==self.tile(B[a],B[b])
                if t[a]==t[b]:
                    assert length(B[a])==length(B[b])==1
                else:
                    assert B[a][1]<=B[b][0]
            if i<j<k:
                A = self.value(i,j),self.value(i,k),self.value(j,k)
                assert A not in ((1,-1,1),(-1,1,-1))
                stats['triples'] += 1
                stats['unequal_widths'] += int(len(set(map(length,B)))>1)
        edge = 0
        for B in leaves:
            mult = 6 if len(set(B))==3 else (3 if len(set(B))==2 else 1)
            edge += mult*sum(map(length,B))
        assert edge<=6*r*r*P
        for i,j in combinations(range(r),2):
            cuts = sorted({self.box((k,i,j))[0] for k in range(r)})
            assert len(cuts)<=self.limit
            assert cuts[0][0]==0 and cuts[-1][1]==r
            assert all(a[1]==b[0] for a,b in zip(cuts,cuts[1:]))
            # Score increases on crossing any genuine face.
            vals = [self.scores[self.lookup[a,i]]+self.scores[self.lookup[a,j]]
                    for a,_ in cuts]
            assert all(a<b for a,b in zip(vals,vals[1:]))
            stats['crossings'] += len(cuts)-1


def demand(i,j,sign,w=4):
    if sign==1:
        return Demand(w*i+3,w*j+1,w*i+3,w*j+3)
    return Demand(w*i,w*j,w*i+2,w*j)


def draw(r,rng,w=4):
    S = {(i,i+1,1) for i in range(r-1)} | {(i,i+1,-1) for i in range(r-1)}
    for _ in range(r*6):
        i,j = sorted(rng.sample(range(r),2))
        k = rng.choice((-1,1))
        if all(not ((i<u<j<v if k==1 else u<i<v<j) and k!=s)
                   for u,v,s in S):
            S.add((i,j,k))
    return [demand(*e,w) for e in sorted(S)]


def conflict(r=32):
    assert r>=32
    return [demand(*t) for t in ((4,8,1),(7,11,1),(2,30,-1),(8,16,1),(14,29,1))]


def run(rounds):
    stats = Counter()
    rng = Random(20261228)
    Map(32,conflict(),stats=stats)
    assert stats['initial_cycles']>0
    pairs = list(combinations(range(4),2))
    for U in product(range(4),repeat=6):
        if U[1]&1 and U[4]&2:
            continue
        raw = [demand(i,j,s) for (i,j),flag in zip(pairs,U)
               for k,s in [(1,1),(2,-1)] if flag&k]
        Map(4,raw,stats=stats)
        stats['exhaustive'] += 1
    for r in [8,16,32,64]:
        for _ in range(rounds):
            Map(r,draw(r,rng),stats=stats)
    assert stats['arrows'] and stats['unequal_widths']
    print(dict(stats))


if __name__=='__main__':
    ap = ArgumentParser()
    ap.add_argument('--test',action='store_true')
    ap.add_argument('--rounds',type=int,default=8)
    ap.add_argument('--m',type=int,default=10**100)
    ap.add_argument('--q',type=int,default=2)
    args = ap.parse_args()
    if args.test:
        if not __debug__:
            raise SystemExit('Enable assertions.')
        run(args.rounds)
    else:
        m,q = args.m,args.q
        ans,r = best(m,q)
        print('r = 2^'+str(power(r)))
        print('Upper bound:',ans)
        print('Gap:',ans-(comb(m+2-q,3)+m))
        print('Minimum with the cups-caps bound:',min(ans,comb(m+2,3)))
