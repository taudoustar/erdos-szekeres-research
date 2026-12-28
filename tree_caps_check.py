"""Independent numerical check of the source-certificate form of tree_caps.py.

All indices here are zero based except for original and compressed labels.
Synthetic data have increasing edge coordinates. The endpoint hypotheses
are checked explicitly on retained sources, not assumed for arbitrary tables.
"""
from bisect import bisect_right, bisect_left
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, product
from math import comb
from random import Random
from tree_caps import Tree, D, sample, layers


def omit(t,i):
    return t[:i]+t[i+1:]


def insert(t,i,a):
    return t[:i]+(a,)+t[i:]


def weights(sign):
    return (int(sign<=0),int(sign>=0))


def dot(p,t):
    return p[0]*t[0]+p[1]*t[1]


def check(labels, m, q, Q, rng, stats, prefer=False):
    r = Q.r
    size,extra = divmod(m-q,r)
    assert size>=q
    walls = [1+size*i+min(extra,i) for i in range(r+1)]
    M = walls[-1]

    def block(a):
        return bisect_right(walls,a)-1

    def wall(a):
        return a-walls[block(a)] < q

    def fine(v):
        return tuple(map(block,v))

    rank = list(range(3))
    rng.shuffle(rank)
    W = [rng.randrange(1,20) for _ in rank]
    V = sorted(set(labels),key=lambda v:(sum(i*j for i,j in zip(W,v)),v))
    n = len(V)
    assert all(v==tuple(sorted(v)) and 1<=v[0]<=v[-1]<=m for v in V)
    C = {}
    incoming = [[] for _ in V]
    for x,y in combinations(range(n),2):
        v,w = V[x],V[y]
        colors = [i for i in rank if v[i]<w[i]]
        if prefer:
            unit = [i for i in colors if w[i]==v[i]+1]
            c = unit[0] if unit else colors[0]
        else:
            c = rng.choice(colors)
        C[x,y] = c
        incoming[y].append((x,c))

    kept = [x for x,v in enumerate(V) if sum(map(wall,v))<2]
    ends = defaultdict(list)
    for x in kept:
        v = V[x]
        if v[-1]>=M and block(v[0])<block(v[1]):
            ends[Q.block(*fine(v[:2]))].append(x)

    def routes(s):
        # Bit h is present at color i iff an h-vertex chain from s can append i.
        P = [[0]*3 for _ in V]
        P[s] = [2]*3
        for y in range(s+1,n):
            for x,c in incoming[y]:
                if x>=s:
                    P[y][c] |= P[x][c]<<1
            P[y][1] |= P[y][0]
            P[y][2] |= P[y][1]
            assert all(b.bit_length()-1<=max(0,V[y][i]-V[s][0]+1)
                       for i,b in enumerate(P[y]))
        return P

    tables = {}
    sources = defaultdict(list)
    forbidden = set()
    for s in kept:
        v = V[s]
        if v[0]>q or block(v[1])==block(v[2]):
            continue
        J = Q.block(*fine(v[1:]))
        table = routes(s)
        for e in ends[J]:
            flags = table[e][2] >> M
            if flags:
                stats['long_links'] += 1
                a = V[e][0]<=v[1]+1
                b = V[e][1]<=v[2]+1
                if flags>1 or (a and Q.sign[J]!=1) or (b and Q.sign[J]!=-1):
                    forbidden.add(s)
                    break
        else:
            tables[s] = table
            sources[J].append(s)
    kept = [v for v in kept if v not in forbidden]
    stats.update(cases=1,rows=n,retained=len(kept),excluded=len(forbidden),sources=len(tables))

    @lru_cache(None)
    def T(x,i,J):
        t = max([V[x][i]-q+1]+[tables[s][x][i].bit_length()-1 for s in sources[J]])
        assert 1<=t<=M and t<=V[x][i]<=t+q-1
        return t

    @lru_cache(None)
    def bound(x,i,J,b):
        W = weights(Q.sign[J])
        Z = Q.cuts[J]
        pos = bisect_left(Z,b)
        assert Z[pos]==b
        shift = q*(len(Z)-1)
        # Shift is charged only for passive values already to the left.
        paid = shift*sum(W[:i])
        active = T(x,i,J)
        value = max((dot(W,V[s][1:]) for s in sources[J]
                     if tables[s][x][i] >> active & 1), default=-10*m)
        return value + q*sum(W)*pos-paid

    def mark(x,i,J,b):
        assert V[x][i] in range(walls[b],walls[b]+q)
        assert T(x,i,J)==walls[b]
        score = dot(weights(Q.sign[J]),omit(V[x],i))
        flag = score<=bound(x,i,J,b)
        assert (b!=0 or flag) and (b!=r or not flag)
        stats['wall_yes' if flag else 'wall_no'] += 1
        return flag

    solo = defaultdict(list)
    double = defaultdict(list)
    triple = Counter()
    blind = Counter()

    for x in kept:
        v = V[x]
        z = [i for i,u in enumerate(v) if wall(u)]
        if not z:
            ids = fine(v)
        else:
            i, = z
            a,b = fine(omit(v,i))
            if a==b:
                blind[a] += 1
                continue
            J = Q.block(a,b)
            w = block(v[i])
            u = T(x,i,J)
            left = Q.box(insert((a,b),i,w-1)) if w else None
            right = Q.box(insert((a,b),i,w)) if w<r else None
            if left==right:
                stats['interior_walls'] += 1
                g = w
            elif u==walls[w]:
                g = w if mark(x,i,J,w) else w-1
            else:
                g = w-int(u<walls[w])
                stats['wall_shift'] += 1
            assert 0<=g<r
            ids = insert((a,b),i,g)
        assert ids==tuple(sorted(ids))
        box = Q.box(ids)
        H,*B = box
        if len(set(B))==3:
            solo[box].append(x)
        elif len(set(B))==2:
            assert H==r
            i = 0 if B[0]==B[1] else 1
            j = 2-2*i
            assert not wall(v[j]) and block(v[j])==B[j]
            double[B[i],B[j],v[j]].append((x,i))
        else:
            assert H==r and not z
            triple[B[0]] += 1

    used = set()
    for box,rows in solo.items():
        H,*B = box
        f = r//H
        left = [k*f for k in B]
        J = [Q.tile(H,*omit(B,i)) for i in range(3)]
        assert Q.arrows(box) not in ((1,-1,1),(-1,1,-1))
        for x in rows:
            A = [T(x,i,J[i]) for i in range(3)]
            choices,eq = [],[]
            for i,t in enumerate(A):
                l,u = left[i],left[i]+f
                assert walls[l]<=t<=walls[u]
                if t==walls[l]:
                    assert mark(x,i,J[i],l)
                    choices.append([t])
                elif t==walls[u]:
                    assert not mark(x,i,J[i],u)
                    choices.append([t-1])
                else:
                    choices.append([t-1,t])
                    eq.append(i)
            def satisfies(Y):
                return all(Y[i]==A[i]-1+int(dot(weights(Q.sign[J[i]]),omit(Y,i))
                                             <=bound(x,i,J[i],left[i])) for i in eq)
            solutions = [Y for Y in product(*choices) if satisfies(Y)]
            assert solutions
            assert all(Y not in used for Y in solutions)
            assert all(1<=Y[0]<=Y[1]<=Y[2]<M for Y in solutions)
            used.update(solutions)
            stats['unique_choices'] += len(solutions)
            stats['distinct_rows'] += 1
            stats['coarse_rows'] += int(H<r)
            stats['mixed_rows'] += int(len({tile[0] for tile in J})>1)

    for (a,b,w),rows in double.items():
        J = Q.block(a,b)
        L,U = walls[a],walls[a+1]
        shift = q*(len(Q.cuts[J])-1)
        # All routes inside this projected triangle, with red/blue switch
        # allowed on the diagonal. Test that no path has the forbidden shift.
        assert len(rows)<=comb(U-L+1,2)+D(shift)
        tags = {}
        for x,i in rows:
            p = T(x,i,J),T(x,i+1,J)
            assert L<=p[0]<=p[1]<=U
            if p[0]==L:
                assert mark(x,i,J,a)
            if p[1]==U:
                assert not mark(x,i+1,J,a+1)
            assert p not in tags
            tags[p] = x
        red,blue = {},{}
        for u in range(L,U+1):
            for v in range(L,U+1):
                p = (u,v)
                if p in tags:
                    z = [v] if u==L else [-1]
                    for y in range(v-1,v+2):
                        t = (u-1,y)
                        if t in tags and C.get((tags[t],tags[p]))==i:
                            z.append(red[t])
                    red[p] = max(z)
                p = (v,u)
                if p in tags:
                    z = [red[p]] if v==u else [-1]
                    for y in range(v-1,v+2):
                        t = (y,u-1)
                        if t in tags and C.get((tags[t],tags[p]))==i+1:
                            z.append(blue[t])
                    blue[p] = max(z)
                    if u==U:
                        assert blue[p]<v+shift
                        stats['panel_paths'] += int(blue[p]>=0)
        stats['repeated_rows'] += len(rows)
        stats['projections'] += 1
    for i in range(r):
        width = walls[i+1]-walls[i]-q
        assert triple[i]<=comb(width+2,3)
        assert blind[i]<=q*(r+1)*comb(width+1,2)
    stats['blind_rows'] += sum(blind.values())
    stats['same_rows'] += sum(triple.values())
    assert len(kept)==sum(map(len,solo.values()))+sum(map(len,double.values()))+sum(
        blind.values())+sum(triple.values())


def test():
    rng = Random(20261227)
    stats = Counter()
    for q in (1,2):
        for m,r in [(9+q,2),(13+q,2),(16+q,4),(24+q,8),(96+q,32),(192+q,64)]:
            for step in range(8):
                if m<=25:
                    pts = list(combinations_with_replacement(range(1,m+1),3))
                    V = rng.sample(pts,min(len(pts),rng.randrange(80,350)))
                else:
                    V = [tuple(sorted(rng.choices(range(1,m+1),k=3))) for _ in range(360)]
                Q = Tree(r,sample(r,rng)) if step%2 else Tree(r)
                check(V,m,q,Q,rng,stats,step%3==0)
        # A dense, one-wall family produces nontrivial full length witnesses.
        m = 11+q
        T = list(combinations_with_replacement(range(1,m+1),3))
        for step in range(4):
            Q = Tree(2,sample(2,rng))
            check(T,m,q,Q,rng,stats,step%2==0)
    print(dict(stats))
    for k in ('long_links','sources','interior_walls','wall_yes','wall_no','wall_shift',
              'coarse_rows','mixed_rows','repeated_rows','distinct_rows','projections'):
        assert stats[k]>0,k


if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Enable assertions.')
    test()

