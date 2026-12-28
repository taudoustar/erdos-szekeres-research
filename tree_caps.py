"""Dyadic estimates and incidence tests for 五点帽的树形分块.md.

Blocks are numbered from zero. A pair (i,j) in A or B is always normalized
with i<j. Its arrow points right for A, left for B.
"""
from argparse import ArgumentParser
from collections import Counter
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, permutations, product
from math import comb, isqrt
from random import Random


def scales(r):
    assert r >= 2 and r & (r - 1) == 0
    return [1 << x for x in range(r.bit_length())]


def mass(r):
    return 4 * r * (11 + 6 * (r.bit_length() - 1))


def D(a):
    return (a + 1) * (a + 2) // 2


def estimate(m, q, r):
    """Only parameters. Use the smaller of (15) and the uniform estimate."""
    assert q in (1, 2) and r * q <= m - q
    scales(r)
    w, e = divmod(m - q, r)
    K = w + (e > 0) + q
    t = comb(m + 2 - q, 3)
    deletions = 3*q*q*(r+1)**2*m + 2*q*m*r + 4*q*m*K + 4*q*r*K*K
    blind = q*((r-e)*comb(w-q+1, 2) + e*comb(w-q+2, 2))
    uniform = (r-1)*(m-q-r*q)*D(q*r)
    dyadic = 1176*q*q*K*r*r*mass(r)
    excess = deletions + blind + min(uniform, dyadic)
    return t + excess, r, 'uniform' if uniform <= dyadic else 'dyadic'


def best(m, q):
    if q not in (1, 2) or m < 3*q:
        raise ValueError('Choose q=1 or 2, m >= 3q.')
    return min(estimate(m,q,r) for r in scales(1 << (((m-q)//q).bit_length()-1)) if r>1)


def reverse(E, H):
    return {(H-1-j,H-1-i) for i,j in E}


def short(A, B):
    last = {}
    for i,k in B:
        last[i] = max(last.get(i,-1),k)
    return {(i,j) for i,j in A if last.get(i,-1) >= j}


def outer(A,B):
    right, left = {}, {}
    for i,j in A:
        right.setdefault(i,set()).add(j)
        left.setdefault(j,set()).add(i)
    return {(i,k) for i,k in B if right.get(i,set()) & left.get(k,set())}


def compatible(A,B,H,r):
    for i,j in A:
        for u,v in B:
            if (i <= u < j <= v if H == r else i < u < j < v):
                return False
    return True


def layers(r):
    return {s:(set(),set()) for s in scales(r)}


def include(R, r, H, i, j, sign):
    """Add the relation and all its projections, unless inconsistent."""
    new = []
    while i < j:
        A,B = R[H]
        S = R[H][sign]
        if (i,j) in S:
            break
        if not compatible(A if sign else {(i,j)}, {(i,j)} if sign else B,H,r):
            return False
        new.append((S,i,j))
        H,i,j = H//2,i//2,j//2
    for S,i,j in new:
        S.add((i,j))
    return True


def track(R,r,flip,features):
    """One of the two symmetric halves of E_H."""
    S = {H:(reverse(B,H),reverse(A,H)) if flip else (A,B)
         for H,(A,B) in R.items()}
    T = {G:outer(*S[G]) for G in S}
    marks = {}
    for H,(A,B) in S.items():
        E = short(A,B)
        assert len(E) <= 2*H and len(T[H]) <= 3*H
        features['outer'] += len(T[H])
        for G in S:
            if G > H or not T[G]:
                continue
            f = H//G
            rightmost = {}
            for u,v in B:
                P = (u//f, v//f)
                if P in T[G]:
                    rightmost[P] = max(rightmost.get(P,-1), u)
            fill = {(u,v) for (_,k),u in rightmost.items() for v in range(k*f,k*f+f)}
            assert len(fill) <= 3*H
            if G < H:
                features['descendant_marks'] += len(fill-E)
            E.update(fill)
        marks[H] = reverse(E,H) if flip else E
    return marks


class Tree:
    def __init__(self, r, R=None, features=None):
        self.r = r
        self.R = layers(r) if R is None else R
        if features is None:
            features = Counter()
        self.sizes = scales(r)
        for H,(A,B) in self.R.items():
            assert compatible(A,B,H,r)
            for F in (0,1):
                for i,j in self.R[H][F]:
                    assert 0 <= i < j < H
                    assert i//2 == j//2 or (i//2,j//2) in self.R[H//2][F]
        L = track(self.R,r,False,features)
        U = track(self.R,r,True,features)
        E = {H:L[H] | U[H] | {(i,i) for i in range(H)} for H in self.sizes}
        self.mark = E
        w = Counter()
        for H in self.sizes:
            assert len(E[H]) <= (11+6*(H.bit_length()-1))*H
            for i,j in E[H]:
                for v in (i,j):
                    h = H
                    while h:
                        w[h,v] += 1
                        h,v = h//2,v//2
        self.weight = w
        self.heavy = {(H,i) for H,i in w if w[H,i] > H}
        self.h = len(self.heavy)
        assert w[1,0] <= mass(r)
        assert self.h**2 < 16*mass(r)
        assert sum(H for H,_ in self.heavy) <= 2*mass(r)
        self.stop = {}
        self.sign = {}
        for i,j in combinations_with_replacement(range(r),2):
            for H in self.sizes:
                a,b = i*H//r,j*H//r
                if H==r or ((H,a) not in self.heavy and (H,b) not in self.heavy
                            and (a,b) not in E[H]):
                    self.stop[i,j] = J = (H,a,b)
                    A,B = self.R[H]
                    assert (a,b) not in A or (a,b) not in B
                    self.sign[J] = 1 if (a,b) in A else (-1 if (a,b) in B else 0)
                    break
        self.cuts = {J:{0,r} for J in self.sign if J[1]!=J[2]}
        for J,Z in self.cuts.items():
            H,a,b = J
            for c in range(H):
                Z.add(c*r//H)
            # Superset of the split points. No access to any individual trajectory.
            if H<r:
                for G in self.sizes:
                    if not H <= G < r:
                        continue
                    f = G//H
                    need = {k for k in range(G) if (G,k) in self.heavy}
                    for x,y in E[G]:
                        if x//f in (a,b):
                            need.add(y)
                        if y//f in (a,b):
                            need.add(x)
                    Z.update(k*(r//G)+r//(2*G) for k in need)
            assert len(Z)-1 <= min(r,3*H+self.h)
            self.cuts[J] = tuple(sorted(Z))
        t = sum(2*H*H for (i,j),(H,_,_) in self.stop.items() if i!=j)
        g = sum(2*(len(self.cuts[J])-1)**2 for (i,j),J in self.stop.items() if i!=j)
        assert t <= 20*r*r*mass(r) and g <= 392*r*r*mass(r)
        features['trees'] += 1
        features['rectangles'] += len(self.cuts)
        features['shortened'] += sum(len(z)<=r for z in self.cuts.values())

    def block(self,i,j):
        return self.stop[min(i,j),max(i,j)]

    def box(self, ijk):
        i,j,k = ijk
        H = max(self.block(x,y)[0] for x,y in combinations(ijk,2))
        return (H,i*H//self.r,j*H//self.r,k*H//self.r)

    def tile(self,H,i,j):
        """Underlying terminal rectangle of two positions in a leaf box."""
        f = self.r//H
        return self.block(i*f,j*f)

    def arrows(self, box):
        H,*b = box
        return tuple(self.sign[self.tile(H,b[i],b[j])]
                     for i,j in ((0,1),(0,2),(1,2)))

    def verify(self, features):
        r = self.r
        for i,j,k in combinations_with_replacement(range(r),3):
            ijk = (i,j,k)
            B = self.box(ijk)
            H,*b = B
            f = r//H
            if i<j<k:
                assert b[0] < b[1] < b[2]
                assert self.arrows(B) not in ((1,-1,1),(-1,1,-1))
                if len({self.block(u,v)[0] for u,v in combinations(ijk,2)})>1:
                    features['mixed'] += 1
            else:
                assert H==r
            for x in range(3):
                u,v = ijk[:x]+ijk[x+1:]
                if u==v:
                    continue
                J = self.block(u,v)
                Z = self.cuts[J]
                assert b[x]*f in Z and b[x]*f+f in Z
                assert self.tile(H,u//f,v//f)==J
                # When an interval is crossed, exactly the coincident
                # passive coordinate changes from the right to the left.
                for y in (u,v):
                    assert ((y//f==b[x]) == (b[x]*f<=y<b[x]*f+f))
                    if y//f==b[x]:
                        assert f==1
            features['boxes_checked'] += 1


def bool_checks(features):
    B = list(product((0,1),repeat=2))
    eqs = [f for f in product((0,1),repeat=4)
           if f[0]>=f[1]>=f[3] and f[0]>=f[2]>=f[3]]
    for order in permutations(range(3)):
        allow = []
        for i in range(3):
            j,k = [j for j in range(3) if i!=j]
            # Transfer a high unit to the low position.
            allow.append([f for f in eqs
                          if (f[2]<=f[1] if order[j]>order[k] else f[1]<=f[2])])
        for system in product(*allow):
            assert any(all(z[i]==system[i][B.index(z[:i]+z[i+1:])] for i in range(3))
                       for z in product((0,1),repeat=3))
            features['systems'] += 1


def sample(r,rng):
    R = layers(r)
    for _ in range(4*r):
        H = rng.choice(scales(r)[1:])
        a,b = sorted(rng.sample(range(H),2))
        include(R,r,H,a,b,rng.randrange(2))
    return R


def run(rounds=30):
    stats = Counter()
    bool_checks(stats)
    pairs = list(combinations(range(4),2))
    for flags in product((0,1,2),repeat=len(pairs)):
        for parent in range(4):
            R = layers(4)
            if all(include(R,4,4,i,j,x-1) for x,(i,j) in zip(flags,pairs) if x):
                for c in (0,1):
                    if parent >> c & 1:
                        R[2][c].add((0,1))
                A,B = R[2]
                if any(x and (i//2,j//2)==(0,1) and not (parent >> (x-1) & 1)
                       for x,(i,j) in zip(flags,pairs)):
                    continue
                Tree(4,R,stats).verify(stats)
                stats['exhaustive'] += 1
    rng = Random(20261228)
    for r in (8,16,32,64):
        for _ in range(rounds):
            Tree(r,sample(r,rng),stats).verify(stats)
    assert all(stats[k] for k in ('outer','descendant_marks','mixed','shortened'))
    print(dict(stats))


if __name__=='__main__':
    ap = ArgumentParser()
    ap.add_argument('--m',type=int,default=10**24)
    ap.add_argument('--q',type=int,default=2)
    ap.add_argument('--r',type=int)
    ap.add_argument('--test',action='store_true')
    ap.add_argument('--rounds',type=int,default=30)
    args = ap.parse_args()
    if args.test:
        if not __debug__:
            raise SystemExit('Enable Python assertions.')
        run(args.rounds)
    else:
        m,q = args.m,args.q
        ans,r,term = estimate(m,q,args.r) if args.r else best(m,q)
        lower = comb(m+2-q,3)+m
        print(f'm={m}, q={q}, r={r}, controlling term: {term}')
        print('Construction:',lower)
        print('Upper bound:',ans)
        print('Remaining gap:',ans-lower)
        print('Minimum with the classical cups-caps bound:',min(ans,comb(m+2,3)))
