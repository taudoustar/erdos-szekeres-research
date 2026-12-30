"""Two threshold compression for paths with constrained endpoints.
Python 3.9+. Requires the companion interlace.py.
"""
from argparse import ArgumentParser
from itertools import combinations, product
from random import Random
from interlace import words, step, compatible, legal


def le(x,y):
    return all(a <= b for a,b in zip(x,y))


def split(p,d,D):
    S=set(words(p,d-1)); D=set(D)
    L={s for s in S if any(le(s,t) for t in D)}
    K=L-D
    assert D<=S and not any(le(s,t) for t in K for s in D)
    return K,L


def ribbon(x,D):
    return any(tuple(t-1 for t in x[:i])+x[i+1:] in D for i in range(len(x)))


def active(v,D):
    return any(v[:i]+v[i+1:] in D for i in range(len(v)))


def stage(p,d,D):
    A={(1,)+s for s in D}
    B={tuple(a+1 for a in s)+(p+1,) for s in D}
    I=set(words(p,d,2))
    C={x for x in I if ribbon(x,D)}
    slots={v for v in words(p,d) if active(v,D)}
    assert len(slots)==len(D)+len(C)
    assert {unroll(v,D,p,d) for v in slots}==A|C
    return A|B|C,slots


def context(v,i,p):
    return tuple(sorted(max(1,min(p,t)) for j,t in enumerate(v) if j!=i))


def choose(x,z,p,K,L):
    """Every change fixes at least one additional coordinate permanently."""
    n=len(x)
    assert step(z,x) and le(z[0:-1],z[1:]) and le(x[0:-1],x[1:])
    marked=[a==b for a,b in zip(x,z)]
    v=[a-int(t) for a,t in zip(x,marked)]
    I=range(n)
    its=0
    while True:
        keep=[a==b for a,b in zip(v,z)]
        want=[x[i]-int(context(v,i,p) not in (L if marked[i] else K)) for i in I]
        assert all(want[i]==v[i] for i in I if keep[i])
        hi=max((i for i in I if marked[i] and not keep[i]),default=-1)
        lo=min((i for i in I if not marked[i] and not keep[i]),default=n)
        if hi>=0 and want[hi]==z[hi]:
            v[hi]=z[hi]
        elif lo<n and want[lo]==z[lo]:
            v[lo]=z[lo]
        else:
            assert v==want
            if v==sorted(v):
                return tuple(v),its
            assert lo<hi and x[lo]==x[hi]
            assert v[lo]==z[hi] and v[hi]==z[lo]
            v[lo],v[hi]=v[hi],v[lo]
        its+=1
        assert its<=n


def compress(p,d,D,plan):
    """plan[z]=x on the real vertices. Returns x -> new label."""
    K,L=split(p,d,D)
    R,slots=stage(p,d,D)
    assert legal(p+1,d,plan) and set(plan.values()) <= R
    ans={}
    for z,x in plan.items():
        w,_=choose(x,z,p,K,L)
        assert w in slots and w not in ans.values()
        assert not (w[0]==1 and w[1:] in K)
        assert not (w[-1]==p and w[:-1] not in L)
        ans[x]=w
    assert len(R-set(plan.values()))>=len(D)
    return ans


def word(t,p):
    w=['H']*(p+len(t))
    for i,a in enumerate(t):
        w[i+a-1]='V'
    return ''.join(w)


def dual(t,p):
    w=word(t,p)[::-1]
    return tuple(w[:i].count('V')+1 for i,c in enumerate(w) if c=='H')


def dual_edge(p,d,x,y,c,u):
    """c,u use one-based indexing. y gains the cell (u,c) over x."""
    assert x[c-1]<=u<y[c-1]
    a,b=p+1-u,d+1-c
    assert dual(x,p)[a-1]<=b<dual(y,p)[a-1]
    return a,b


def exhaustive(p,d):
    S=words(p,d-1)
    def closed(K):
        return all(t in K for s in K for t in S if le(t,s))
    lower=[set(t) for r in range(len(S)+1) for t in combinations(S,r)
           if closed(t)]
    Z=words(p,d)
    X=words(p+1,d)
    cand=[(x,z) for x in X for z in Z if step(z,x)]
    for x in X:
        assert dual(dual(x,p),d)==x
        for y in X:
            for i,(a,b) in enumerate(zip(x,y)):
                for u in range(a,b):
                    dual_edge(p,d,x,y,i+1,u)
    for s in S:
        assert dual(dual(s,p-1),d-1)==s
    n=cases=0
    for L in lower:
        for K in lower:
            if not K<=L:continue
            n+=1
            D=L-K; R,slots=stage(p,d,D)
            W,_=stage(d,p,{dual(s,p-1) for s in D})
            assert {x for x in R if x[0]==1 or x[-1]==p+1}==(
                {dual(y,d) for y in W if y[0]==1 or y[-1]==d+1})
            seen={}
            for x,z in cand:
                v,_=choose(x,z,p,K,L)
                cases+=1
                if x not in R:
                    continue
                assert v in slots and not(v[0]==1 and v[1:] in K)
                assert not(v[-1]==p and v[:-1] not in L)
                for y,w in seen.setdefault(v,[]):
                    assert not compatible(z,x,w,y)
                seen[v].append((x,z))
    return n,cases


def sample(seed,count):
    rr=Random(seed)
    nb=0
    for _ in range(count):
        p=rr.randint(2,6); d=rr.randint(2,6)
        if p+d>10:d=10-p
        S=words(p,d-1)
        def ideal(X):
            tops=rr.sample(list(sorted(X)),rr.randint(0,min(len(X),5)))
            return {s for s in X if any(le(s,t) for t in tops)}
        L=ideal(S); K=ideal(L); D=L-K
        R,slots=stage(p,d,D)
        U=[(x,z) for x in sorted(R) for z in words(p,d) if step(z,x)]
        rr.shuffle(U)
        Q={}
        for x,z in U:
            if all(compatible(z,x,w,y) for w,y in Q.items()):
                Q[z]=x
        compress(p,d,D,Q)
        nb+=len(Q)
    return nb


def unroll(v,D,p,d):
    """The first parameter obtained by deleting an entry of the compressed label."""
    i=next(i for i in range(d) if v[:i]+v[i+1:] in D)
    x=tuple(t+1 if j<i else t for j,t in enumerate(v))
    assert x[-1]<=p and tuple(sorted(x))==x
    assert i==next(j for j in range(d)
                   if tuple(t-1 for t in x[:j])+x[j+1:] in D)
    return x


def step_paths(p,d,D,X,C):
    """All complete paths in an ordered list of labels. Used only for seven points."""
    R,_=stage(p,d,D)
    paths=set()

    def go(path,mn):
        a=len(path)
        i=path[-1]; x=X[i]
        if a==p+1:
            paths.add(path)
            return
        for j in range(i+1,len(X)):
            y=X[j]; b=C[i,j]
            if y not in R or b<mn or x[b-1]!=a or y[b-1]!=a+1:continue
            if any(abs(u-v)>1 for u,v in zip(x,y)):continue
            go(path+(j,),b)
    for i,x in enumerate(X):
        if x[0]==1 and x in R:go((i,),1)
    return paths


def check_plane():
    from sign_sweeps import ranks
    Y=[13,13,7,14,0,14,16]
    det={(i,j,k):(j-i)*(Y[k]-Y[i])-(k-i)*(Y[j]-Y[i])
         for i,j,k in combinations(range(7),3)}
    assert min(map(abs,det.values()))==1
    signs={t:1 if v>0 else -1 for t,v in det.items()}
    m,d,X,C,U,_=ranks(signs,7)
    p=m-1
    assert (p,d)==(3,2)
    assert X==[(1,1),(1,2),(2,2),(1,3),(3,3),(2,4),(4,4)]
    cups={s for s in combinations(range(7),4)
          if all(signs[t]>0 for t in combinations(s,3))}
    assert cups=={(0,1,3,6),(0,1,5,6),(1,2,4,5),(1,2,4,6)}
    assert all(X[s[0]][1]+1!=X[s[-1]][0] for s in cups)
    S=set(words(p,d-1))
    D={(1,),(3,)}
    assert stage(p,d,S)[0]-set(X)=={(2,3),(3,4)}
    R={x for x in words(p,d,2) if ribbon(x,D)}|{(1,)+s for s in D}
    R|={tuple(v+1 for v in s)+(p+1,) for s in D}
    assert R-set(X)=={(2,3)}
    assert all(any(X[i] not in R for i in s) for s in cups)
    DC={(i,j):dual_edge(p,d,X[i],X[j],c,U[i,j])[0] for (i,j),c in C.items()}
    DY=[dual(x,p) for x in X]
    for a in range(1,4):
        for b in range(a,4):
            E={(h,) for h in range(a,b+1)}
            F={dual(t,p-1) for t in E}
            for u,v,J,Q,Z in [(p,d,E,X,C),(d,p,F,DY,DC)]:
                paths=step_paths(u,v,J,Q,Z)
                miss=stage(u,v,J)[0]-set(Q)
                assert len(paths)>=len(J)-len(miss)
    red=step_paths(p,d,S,X,C)
    blue=step_paths(d,p,{dual(t,p-1) for t in S},DY,DC)
    assert (1,2,4,5) in red and (1,3,5) in blue
    assert signs[1,3,5]==-1
    return sorted(red),sorted(blue)


def obstruction():
    U=[('11','11'),('13','13'),('24','23'),('44','33'),('22','12'),('33','22')]
    plan={tuple(map(int,z)):tuple(map(int,x)) for x,z in U}
    assert legal(4,2,plan)
    R,_=stage(3,2,{(1,),(3,)})
    assert R-set(plan.values())=={(2,3)}
    return len(plan)


if __name__=='__main__':
    parser=ArgumentParser(description=__doc__)
    parser.add_argument('--test',action='store_true')
    parser.add_argument('--random',type=int,default=240)
    args=parser.parse_args()
    if args.test:
        if not __debug__: raise RuntimeError('keep assertions on')
        print('Nonconvex example',obstruction())
        print('Geometric paths',check_plane())
        tot=cases=0
        for p,d in product(range(1,6),repeat=2):
            if p+d>8 or len(words(p,d-1))>11:continue
            n,k=exhaustive(p,d)
            tot+=n;cases+=k
            print(p,d,n,k,flush=True)
        print('Nested downsets',tot,'local decisions',cases,flush=True)
        print('Random plans',args.random,'real points',sample(2906,args.random))
