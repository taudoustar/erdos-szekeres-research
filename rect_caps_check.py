"""Global face consistency and integer source certificates for rectangle cuts.
Synthetic inputs satisfy only the ordered label and tested endpoint conditions.
Run after rect_caps.py --test. No external packages.
"""
from bisect import bisect_right
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, product
from math import comb
from random import Random
from rect_caps import Map, draw, demand, length, bound as height_bound
from tree_caps_check import weights, dot, omit, insert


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
        return tuple(block(min(a,M-1)) for a in v)

    # Each expanded box meeting the product of the three coordinate windows.
    def potential(v):
        return {Q.box(ijk) for ijk in product(*[
            {block(max(1,t-q)),block(min(t,M-1))} for t in v])}

    def sensitive(v,B):
        return [i for i,(l,u) in enumerate(B) if not walls[l]+q<=v[i]<walls[u]]

    def candidates(v):
        boxes = potential(v)
        faces = [sensitive(v,B) for B in boxes]
        if any(len(a)>1 for a in faces):
            return None
        assert len(boxes)<=2
        first = faces[0]
        assert all(a==first for a in faces)
        for B in boxes:
            assert B==tuple(sorted(B))
            for i,(l,u) in enumerate(B):
                assert walls[l]<=v[i]<=walls[u]+q-1
                if i not in first:
                    assert l<=fine(v)[i]<u
        if not first:
            assert len(boxes)==1
            return None,None,boxes
        i, = first
        b = block(v[i])
        assert wall(v[i])
        other = omit(fine(v),i)
        subsets = {Q.box(insert(other,i,j)) for j in (b-1,b) if 0<=j<r}
        assert subsets==boxes
        assert len(subsets)==1+int(0<b<r)
        return i,b,boxes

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


    compatible = {}
    for x,v in enumerate(V):
        if (v[0]<=q or v[2]>=M) and sum(map(wall,v))>=2:
            stats['corners'] += 1
            continue
        C0 = candidates(v)
        if C0 is None:
            stats['double_faces'] += 1
            continue
        compatible[x] = C0
        if sum(map(wall,v))>1:
            stats['multiple_kept'] += 1
    kept = list(compatible)
    ends = defaultdict(list)
    for x in kept:
        v = V[x]
        if v[-1]>=M and block(v[0])<block(v[1]):
            ends[Q.lookup[fine(v[:2])]].append(x)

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
        J = Q.lookup[fine(v[1:])]
        table = routes(s)
        for e in ends[J]:
            flags = table[e][2] >> M
            if flags:
                stats['long_links'] += 1
                a = V[e][0]<=v[1]+1
                b = V[e][1]<=v[2]+1
                if flags>1 or (a and Q.sign.get(J,0)!=1) or (b and Q.sign.get(J,0)!=-1):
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

    budget = q*Q.limit

    def progress(b,P):
        if b==r:
            return Q.limit
        return min(b,sum(Q.scores[Q.lookup[b,k]] for k in P))

    @lru_cache(None)
    def criterion(x,i,J,G):
        W = weights(Q.sign.get(J,0))
        active = T(x,i,J)
        paid = budget*sum(W[:i])
        value = max((dot(W,V[s][1:]) for s in sources[J]
                     if tables[s][x][i] >> active & 1),default=-20*m)
        return value + q*sum(W)*G-paid

    def mark(x,i,J,b):
        assert compatible[x][:2]==(i,b) and T(x,i,J)==walls[b]
        P = omit(fine(V[x]),i)
        assert Q.lookup[P]==J
        W = weights(Q.sign.get(J,0))
        flag = dot(W,omit(V[x],i))<=criterion(x,i,J,progress(b,P))
        assert (b!=0 or flag) and (b!=r or not flag)
        stats['wall_yes' if flag else 'wall_no'] += 1
        return flag

    solo = defaultdict(list)
    double = defaultdict(list)
    triple = Counter()
    blind = Counter()


    for x in kept:
        v = V[x]
        i,b,boxes = compatible[x]
        if i is None:
            box, = boxes
        else:
            other = omit(fine(v),i)
            if other[0]==other[1]:
                blind[other[0]] += 1
                continue
            J = Q.lookup[other]
            h = T(x,i,J)
            if h==walls[b]:
                g = b if mark(x,i,J,b) else b-1
            else:
                g = b-int(h<walls[b])
                stats['wall_shift'] += 1
            assert 0<=g<r
            box = Q.box(insert(other,i,g))
            assert box in boxes
        B = box
        if len(set(B))==3:
            solo[B].append(x)
        elif len(set(B))==2:
            i = 0 if B[0]==B[1] else 1
            j = 2-2*i
            assert length(B[i])==1
            l,u = B[j]
            assert walls[l]+q<=v[j]<walls[u]
            if wall(v[j]):
                stats['inside_singleton'] += 1
            double[B[i][0],B[j],v[j]].append((x,i))
        else:
            assert i is None and length(B[0])==1
            triple[B[0][0]] += 1

    used = set()
    for B,rows in solo.items():
        J = [Q.tile(*omit(B,i)) for i in range(3)]
        assert tuple(Q.sign.get(J[i],0) for i in (2,1,0)) not in ((1,-1,1),(-1,1,-1))
        G = [progress(B[i][0],omit(tuple(L for L,U in B),i)) for i in range(3)]
        for x in rows:
            A = [T(x,i,J[i]) for i in range(3)]
            choices,eq = [],[]
            for i,t in enumerate(A):
                l,u = B[i]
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
                return all(Y[i]==A[i]-1+int(dot(weights(Q.sign.get(J[i],0)),omit(Y,i))
                                             <=criterion(x,i,J[i],G[i])) for i in eq)
            solutions = [Y for Y in product(*choices) if satisfies(Y)]
            assert solutions
            assert all(Y not in used for Y in solutions)
            assert all(1<=Y[0]<=Y[1]<=Y[2]<M for Y in solutions)
            used.update(solutions)
            stats['unique_choices'] += len(solutions)
            stats['distinct_rows'] += 1
            stats['unequal_rows'] += int(len(set(map(length,B)))>1)
            stats['with_arrow'] += int(any(tile in Q.sign for tile in J))

    for (a,b,w),rows in double.items():
        J = Q.lookup[tuple(sorted((a,b[0])))]
        L,U = walls[a],walls[a+1]
        shift = budget
        # All routes inside this projected triangle, with red/blue switch
        # allowed on the diagonal. Test that no path has the forbidden shift.
        assert len(rows)<=comb(U-L+1,2)+comb(shift+2,2)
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
        pieces = {Q.lookup[i,j][1] for j in range(r)}
        assert sum(map(length,pieces))==r
        assert triple[i]<=comb(width+2,3)
        assert blind[i]<=q*(len(pieces)+1)*comb(width+1,2)
        spare = q*(len(pieces)-1)*comb(width+q+1,2)+comb(width+q+2,3)
        assert triple[i]+blind[i]<=spare+q*comb(width+1,2)
    stats['blind_rows'] += sum(blind.values())
    stats['same_rows'] += sum(triple.values())
    assert len(kept)==sum(map(len,solo.values()))+sum(map(len,double.values()))+sum(
        blind.values())+sum(triple.values())


def test():
    rng = Random(20261228)
    stats = Counter()
    for q in (1,2):
        for m,r in [(9+q,2),(13+q,2),(16+q,4),(24+q,8),(48+q,16),(96+q,32),(192+q,64)]:
            for step in range(8):
                if m<30:
                    pts = list(combinations_with_replacement(range(1,m+1),3))
                    V = rng.sample(pts,min(len(pts),rng.randrange(80,350)))
                else:
                    V = [tuple(sorted(rng.choices(range(1,m+1),k=3))) for _ in range(360)]
                Q = Map(r,draw(r,rng),check=False) if step%2 else Map(r,check=False)
                check(V,m,q,Q,rng,stats,step%3==0)
        m = 11+q
        T = list(combinations_with_replacement(range(1,m+1),3))
        for step in range(4):
            check(T,m,q,Map(2),rng,stats,step%2==0)
    print(dict(stats))
    for k in ('long_links','sources','inside_singleton','wall_yes','wall_no','wall_shift',
              'double_faces','multiple_kept','unequal_rows','repeated_rows','distinct_rows',
              'projections','with_arrow'):
        assert stats[k]>0,k


if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Enable assertions.')
    test()
