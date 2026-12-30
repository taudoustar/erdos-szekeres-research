"""Ordered subsets and triangular stages. Pure Python 3.9+, one-based layers.
Run python -B staged_paths.py --test with assertions enabled.
"""
from argparse import ArgumentParser
from collections import Counter, defaultdict
from itertools import combinations, product
from random import Random


def join(K,*positions):
    return tuple(sorted(K+positions))


def as_row(s):
    return tuple(x-i for i,x in enumerate(s))


def tag(X):
    # X includes one extra position in [0,n+1].
    return tuple(x-i+1 for i,x in enumerate(X))


def free(n,s):
    return tuple(t for t in range(n+2) if t not in s)


def point(n,s,a):
    return join(s,free(n,s)[a-1])


def valid_arc(x,y,a,c):
    u,v=tag(x),tag(y)
    return (c is not None and u[c]==a and v[c]==a+1 and
            all(abs(i-j)<=1 for i,j in zip(u,v)))


class Plan:
    """A schedule is a list of triples (fixed subset, first step, last step)."""
    def __init__(self,p,d,D,blocks):
        self.p=p; self.d=d; self.n=n=p+d-2
        assert p>=1 and d>=1
        self.D=set(D)
        for s in self.D:
            assert len(s)==d-1 and s==tuple(sorted(set(s)))
            assert all(1<=j<=n for j in s)
        self.pt={(s,a):point(n,s,a) for s in sorted(self.D) for a in range(1,p+2)}
        self.mult=Counter(self.pt.values())
        self.paid=Counter(self.pt[s,1] for s in self.D)
        self.saves=Counter()
        self.ops=[]
        used=set()
        for K,l,u in blocks:
            assert K==tuple(sorted(set(K))) and len(K)==d-2 and 1<=l<=u<=p
            q=free(n,K)
            row=[join(K,q[i]) for i in range(l,u+1)]
            assert set(row)<=self.D
            tickets={(s,a) for s in row for a in range(l,u+1)}
            assert tickets.isdisjoint(used)
            used.update(tickets)
            tags={(i,j):join(K,q[l-1+i],q[l+j])
                  for i in range(u-l+2) for j in range(i,u-l+2)
                  if (i,j)!=(0,u-l+1)}
            assert set(tags.values())=={self.pt[s,a] for s in row for a in range(l,u+2)}
            for i,s in enumerate(row):
                assert tags[0,i]==self.pt[s,l] and tags[i+1,len(row)]==self.pt[s,u+1]
            self.paid.update(x for (i,j),x in tags.items() if i>0)
            self.saves.update(join(K,a,b) for a,b in combinations(q[l:u+1],2))
            self.ops.append((l,u,row,tags,K))
        for s in sorted(self.D):
            for a in range(1,p+1):
                if (s,a) in used:
                    continue
                x,y=self.pt[s,a],self.pt[s,a+1]
                self.ops.append((a,a,[s],None,None))
                self.paid[y]+=1
        self.ops.sort(key=lambda q:q[:2])
        assert self.mult==self.paid+self.saves
        assert set(self.paid)==set(self.mult)
        assert all(2*self.saves[x]<=m for x,m in self.mult.items())

    def solve(self,holes,arc):
        """arc(x,y) returns a zero-based color or None if only y->x exists.
        Return two dictionaries indexed by initial parameters. A surviving
        record is (current parameter, visited labels, edge colors).
        """
        H=set(holes)
        assert H<=self.mult.keys()
        bad={}; pos={}
        for s in sorted(self.D):
            x=self.pt[s,1]
            if x in H:
                bad[s]=x
            else:
                pos[s]=(s,[x],[])
        for l,u,row,tags,K in self.ops:
            enter={i:pos.pop(s) for i,s in enumerate(row) if s in pos}
            if not enter:
                continue
            if tags is None:
                s=row[0]; a,vs,cs=enter[0]
                y=self.pt[s,l+1]
                if y in H:
                    bad[a]=y
                else:
                    c=arc(vs[-1],y)
                    assert valid_arc(vs[-1],y,l,c)
                    pos[s]=a,vs+[y],cs+[c]
                continue
            usable={a:x for a,x in tags.items() if x not in H}
            extra=[x for (i,j),x in tags.items() if i and x in H]
            exits=panel(usable,l,len(row),arc,enter.keys(),K)
            fit=match(exits)
            for i,(a,vs,cs) in enter.items():
                assert len(vs)==l and vs[-1]==tags[0,i]
                if i not in fit:
                    assert extra
                    bad[a]=extra.pop()
                    continue
                j=fit[i]
                assert j in (i-1,i)
                xx,cc=exits[i][j]
                assert row[j] not in pos
                pos[row[j]]=a,vs+xx[1:],cs+cc
        ans={a:(s,vs,cs) for s,(a,vs,cs) in pos.items()}
        assert set(bad).isdisjoint(ans) and set(bad)|set(ans)==self.D
        assert len(pos)==len(ans) and set(bad.values())<=H
        assert not Counter(bad.values())-self.paid
        assert len(ans)>=len(self.D)-sum(self.paid[x] for x in H)
        for s,(t,vs,cs) in ans.items():
            assert len(vs)==self.p+1 and len(cs)==self.p
            assert not H.intersection(vs) and set(vs)<=self.mult.keys()
            assert vs[0]==self.pt[s,1] and vs[-1]==self.pt[t,self.p+1]
            assert all(a-b in (0,1) for a,b in zip(as_row(s),as_row(t)))
            assert cs==sorted(cs)
            for i,(x,y,c) in enumerate(zip(vs,vs[1:],cs)):
                assert arc(x,y)==c and valid_arc(x,y,i+1,c)
        return ans,bad


def panel(tags,l,b,arc,starts,K):
    """Independent layered search. Edges are lifted by testing which
    interval of changing ranks contains the original color."""
    support={x:tuple(i for i,a in enumerate(x) if a not in K) for x in tags.values()}
    out={}
    for r in starts:
        assert (0,r) in tags
        state={((0,r),0):([tags[0,r]],[])}
        for a in range(b):
            nxt={}
            for (u,old),(vs,cs) in state.items():
                for z in range(old,2):
                    if u[z]!=a:
                        continue
                    for delta in (-1,0,1):
                        v=list(u)
                        v[z]+=1; v[1-z]+=delta
                        v=tuple(v)
                        if v not in tags:
                            continue
                        x,y=tags[u],tags[v]
                        c=arc(x,y)
                        if c is None:
                            continue
                        if not (support[x][z]<=c<=support[y][z]):
                            continue
                        assert valid_arc(x,y,a+l,c)
                        nxt[v,z]=vs+[y],cs+[c]
            state=nxt
        out[r]={}
        for ((i,j),last),path in state.items():
            assert j==b and i>=1
            if i in (r,r+1):
                out[r][i-1]=path
    return out


def match(exits):
    own={}
    def fit(i,seen):
        for j in sorted(exits[i]):
            if j in seen:
                continue
            seen.add(j)
            if j not in own or fit(own[j],seen):
                own[j]=i
                return True
        return False
    for i in sorted(exits):
        fit(i,set())
    return {i:j for j,i in own.items()}

def seven(d):
    """A compatible labeling with an arbitrarily long simultaneous drop."""
    from sign_sweeps import ranks
    n=d+1
    K=tuple(range(2,d))
    D=[join(K,r) for r in [1,d,d+1]]
    plan=Plan(3,d,D,[(K,1,3)])
    Y=[13,13,7,14,0,14,16]
    det={(i,j,k):(j-i)*(Y[k]-Y[i])-(k-i)*(Y[j]-Y[i])
         for i,j,k in combinations(range(7),3)}
    assert min(map(abs,det.values()))==1
    signs={q:1 if v>0 else -1 for q,v in det.items()}
    m,c,_,cold,U,_=ranks(signs,7)
    assert (m,c)==(4,2)
    C={e:(d if a==2 else d-1 if U[e]==3 else 1) for e,a in cold.items()}
    X=[(1,)*d,(1,)+(2,)*(d-1),(2,)*d,(1,)+(2,)*(d-2)+(3,),
       (3,)*d,(2,)*(d-1)+(4,),(3,)*(d-2)+(4,4)]
    P=[tuple(t+i-1 for i,t in enumerate(x)) for x in X]
    assert set(P)<=plan.mult.keys() and all(tag(a)==x for a,x in zip(P,X))
    for e,a in C.items():
        i,j=e
        assert X[i][a-1]<=U[e]<X[j][a-1]
    for i,j,k in signs:
        a,b,c=C[i,j],C[i,k],C[j,k]
        assert min(a,c)<=b<=max(a,c)
        assert (a>c if signs[i,j,k]<0 else U[i,j]<U[j,k])
    H=set(plan.mult)-set(P)
    assert H=={join(K,1,n),join(K,d,n+1)}
    edges={(P[i],P[j]):a-1 for (i,j),a in C.items()}
    cups=[r for r in combinations(range(7),4) if all(signs[q]>0 for q in combinations(r,3))]
    ok=[r for r in cups if all(b<=a+1 for a,b in zip(X[r[0]][1:],X[r[-1]][:-1]))]
    assert ok==[(1,2,4,5)]
    ans,bad=plan.solve(H,lambda x,y:edges.get((x,y)))
    assert list(ans)==[D[1]] and ans[D[1]][0]==D[0]
    assert tuple(P.index(x) for x in ans[D[1]][1])==ok[0]
    assert len(bad)==2
    return cups


def options(P):
    for x,y in combinations(sorted(P.mult),2):
        a,b=tag(x),tag(y)
        if any(abs(s-t)>1 for s,t in zip(a,b)):
            continue
        yield [(x,y,c) if s<t else (y,x,c) for c,(s,t) in enumerate(zip(a,b)) if s!=t]


def graph(edges):
    Q={(x,y):c for x,y,c in edges}
    return lambda x,y:Q.get((x,y))


def exhaust(P,limit):
    active=list(options(P))
    cases=0
    for k in range(limit+1):
        for holes in combinations(P.mult,k):
            keep=[q for q in active if not set(q[0][:2]).intersection(holes)]
            for ways in product(*keep):
                P.solve(holes,graph(ways))
                cases+=1
    return cases


def panels(p,d,D):
    n=p+d-2
    for K in combinations(range(1,n+1),d-2):
        q=free(n,K)
        for l in range(1,p):
            for u in range(l+1,p+1):
                if all(join(K,q[i]) in D for i in range(l,u+1)):
                    yield K,l,u


def schedule(p,d,D,rr):
    n=p+d-2
    go=list(panels(p,d,D))
    rr.shuffle(go)
    jobs=[]; used=set()
    for K,l,u in go:
        q=free(n,K)
        a={(join(K,q[i]),j) for i in range(l,u+1) for j in range(l,u+1)}
        if not a.intersection(used):
            jobs.append((K,l,u))
            used.update(a)
    return jobs


def all_schedules(p,d):
    n=p+d-2
    S=list(combinations(range(1,n+1),d-1))
    count=0
    for k in range(len(S)+1):
        for D in combinations(S,k):
            picks=[]
            for K,l,u in panels(p,d,D):
                q=free(n,K)
                picks.append(((K,l,u),{(join(K,q[i]),j)
                                       for i in range(l,u+1) for j in range(l,u+1)}))
            def rec(pos,occupied,L):
                nonlocal count
                Plan(p,d,D,L)
                count+=1
                for j in range(pos,len(picks)):
                    key,req=picks[j]
                    if occupied.isdisjoint(req):
                        rec(j+1,occupied|req,L+[key])
            rec(0,set(),[])
    return count


def rectangle(I):
    """Intervals of weakly increasing PARAMETERS, pairwise strictly separated."""
    D=[tuple(a+i for i,a in enumerate(r)) for r in product(*(range(l,u+1) for l,u in I))]
    jobs=set()
    for j,(l,u) in enumerate(I):
        for s in D:
            jobs.add((s[:j]+s[j+1:],l,u))
    return D,sorted(jobs)


def random_trials(rounds,rr):
    good=skips=double=save=0
    for _ in range(rounds):
        p=rr.randint(2,7); d=rr.randint(2,min(6,10-p)); n=p+d-2
        if _%2 and d<=p+1:
            cut=[0]+sorted(rr.sample(range(1,p),d-2))+[p]
            D,jobs=rectangle([(a+1,b) for a,b in zip(cut,cut[1:])])
            Q=Plan(p,d,D,jobs)
            assert max(Q.paid.values())==1
        else:
            S=list(combinations(range(1,n+1),d-1))
            D=set(rr.sample(S,rr.randint(1,len(S))))
            jobs=schedule(p,d,D,rr)
            Q=Plan(p,d,D,jobs)
        H=rr.sample(list(Q.mult),rr.randint(0,len(D)))
        edges=[rr.choice(q) for q in options(Q)]
        paths,fail=Q.solve(H,graph(edges))
        good+=len(paths); skips+=len(fail)
        save+=sum(Q.saves[x] for x in H)
        double+=sum(sum(a!=b for a,b in zip(s,t))>1 for s,(t,v,c) in paths.items())
    return good,skips,save,double


def main():
    ap=ArgumentParser(description=__doc__)
    ap.add_argument('--test',action='store_true')
    ap.add_argument('--rounds',type=int,default=300)
    args=ap.parse_args()
    if args.test:
        if not __debug__:
            raise RuntimeError("keep assertions on")
        for d in range(2,25):
            cups=seven(d)
        print('Seven-point example, d=2..24',cups,flush=True)
        print('Schedules including empty D',
              [(p,d,all_schedules(p,d)) for p,d in [(2,2),(2,3),(2,4),(3,3),(4,3),(3,4)]],
              flush=True)
        for p,d,K in [(2,2,()),(2,3,(2,)),(3,2,()),(3,3,(2,)),(3,4,(2,3))]:
            D=[join(K,j) for j in free(p+d-2,K)[1:-1]]
            Q=Plan(p,d,D,[(K,1,p)])
            print('Local boards',p,d,exhaust(Q,p-1),flush=True)
        print('Random boards',args.rounds,random_trials(args.rounds,Random(1729)))


if __name__=='__main__':
    main()
