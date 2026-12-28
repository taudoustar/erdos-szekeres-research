"""Endpoints of longest cups, with the labels used by ChordCover.lean.

Python 3.10+, standard library. Input points have distinct x coordinates.
Run with --points file.csv for a certificate, --test for small checks,
or no options to print the five-cap bounds from the note.
"""
from argparse import ArgumentParser
from csv import reader
from itertools import combinations, permutations
from math import comb
from random import Random


def bill(k,d,p=None):
    """Maximum number of points selected, before duplicates are removed."""
    if p is None:
        p=(k-2)//2
    if k<3 or d<2 or not 0<=p<=k-2:
        raise ValueError("Require k>=3, d>=2, 0<=p<=k-2")
    return (comb(p+d-2,d-1)+comb(k-p+d-4,d-1)+2*comb(k+d-3,d-2))


def five(k):
    if k<4:
        raise ValueError("k must be at least four")
    assert bill(k,3)==(k-1)**2//4+2*k
    return comb(k,3)+(comb(k,2)+8*k-14)//3+bill(k,3)


def turns(points):
    if len(set(x for x,y in points))!=len(points):
        raise ValueError("x coordinates must be distinct")
    T={}
    for i,j,h in combinations(range(len(points)),3):
        a,b=points[i]
        c,d=points[j]
        e,f=points[h]
        v=(c-a)*(f-b)-(e-a)*(d-b)
        if v==0:
            raise ValueError(f"collinear points at positions {i,j,h}")
        T[i,j,h]=v>0
    return T


def rank(T,n,sign):
    """Longest chain at a final edge, enlarged to the road rank."""
    last={}
    R={}
    for j in range(1,n):
        for i in range(j):
            last[i,j]=1+max((last[u,i] for u in range(i) if T[u,i,j]==sign),default=0)
        for i in range(j-1,-1,-1):
            r=max(last[u,j] for u in range(i+1) if u==i or T[u,i,j]==sign)
            for b in range(i+1,j):
                r=max(r,min(R[i,b],R[b,j]))
            R[i,j]=r
    for (x,y,z),v in T.items():
        a,b,c=R[x,y],R[x,z],R[y,z]
        assert min(a,c)<=b<=max(a,c)
        if v==sign:
            assert a<c
    assert max(R.values())==max(last.values())
    return R


def chains(T,n,sign):
    """Length in edges for every pair of endpoints, independent of rank()."""
    edge={}
    best={}
    for i,j in combinations(range(n),2):
        paths={i:1}
        for h in range(i):
            if T[h,i,j]==sign:
                for a,q in edge[h,i].items():
                    paths[a]=max(paths.get(a,0),q+1)
        edge[i,j]=paths
        for a,q in paths.items():
            best[a,j]=max(best.get((a,j),0),q)
    return best


def calculate(points,d=None,p=None):
    n=len(points)
    if n<3:
        raise ValueError("at least three points required")
    pts=sorted(points)
    T=turns(pts)
    cups,caps=chains(T,n,True),chains(T,n,False)
    k=max(cups[e]+caps[e] for e in cups)
    if d is None:
        d=max(2,max(caps.values()))
    if not d>=max(2,max(caps.values())):
        raise ValueError("d must bound all caps in edges, and be at least two")
    if p is None:
        p=(k-2)//2
    bound=bill(k,d,p)
    U=rank(T,n,True)
    C={e:d+1-v for e,v in rank(T,n,False).items()}
    t=[tuple(1+max((U[i,j] for i in range(j) if C[i,j]<=h),default=0)
             for h in range(1,d+1)) for j in range(n)]
    assert len(set(t))==n
    for (i,j),c in C.items():
        assert t[i][c-1]<=U[i,j]<t[j][c-1]
    S=[i for i,w in enumerate(t) if w[0]==1]
    E=[i for i,w in enumerate(t) if w[-1]==k]
    top={i for i in S if not any(t[i][:-1]==t[j][:-1] and t[i][-1]<t[j][-1] for j in S)}
    bottom={i for i in E if not any(t[i][1:]==t[j][1:] and t[i][0]>t[j][0] for j in E)}
    left={i for i in S if t[i][-1]<=p}
    right={i for i in E if t[i][0]>=p+3}
    A=top|bottom|left|right
    assert len(top)+len(bottom)+len(left)+len(right)<=bound
    edges=[e for e,q in cups.items() if q==k-1]
    gaps=[]
    for x,y in edges:
        assert x in S and y in E and caps[x,y]==1
        assert x in A or y in A
        if x not in top and y not in bottom:
            g=t[y][0]-t[x][-1]
            assert g>=2
            gaps.append((x,y,g))
    if d==3 and k>=4:
        assert n<=five(k)
    # Keep only essential endpoint choices from this particular cover.
    for i in sorted(A,reverse=True):
        B=A-{i}
        if all(x in B or y in B for x,y in edges):
            A.remove(i)
    chosen=sorted(A)
    assert all(x in A or y in A for x,y in edges)
    return k,d,pts,t,edges,gaps,chosen


def test():
    rng=Random(271227)
    data=[list(enumerate([3,-9,-1,8,11,30,45,54]))]
    for n in range(3,8):
        for ys in permutations(range(n)):
            pts=list(enumerate(ys))
            try:
                turns(pts)
            except ValueError:
                continue
            data.append(pts)
    for n in range(5,16):
        for _ in range(200):
            data.append([(i,rng.randrange(10**10)) for i in range(n)])
    c=e=g=fit=0
    exp=None
    assert calculate(data[0])[5]==[(0,7,2)]
    for pts in data:
        k,d,_,t,edges,gaps,_=calculate(pts)
        c+=1
        e+=len(edges)
        g+=len(gaps)
        for x,y,q in gaps:
            if q==2:
                fit+=1
                if exp is None and d==3 and k>=5:
                    exp=(pts,t,x,y)
    print("sets",c,"endpoint pairs",e,"with two auxiliaries",g,"gap two",fit)
    if exp:
        print("gap two example",exp)


def main():
    parser=ArgumentParser(description=__doc__)
    parser.add_argument("--test",action="store_true")
    parser.add_argument("--points",help="two integers x,y per line")
    parser.add_argument("--d",type=int,help="cap edge bound")
    parser.add_argument("--p",type=int,help="cut, default floor((k-2)/2)")
    args=parser.parse_args()
    if args.test:
        test()
    elif args.points:
        with open(args.points,encoding="utf-8-sig",newline="") as f:
            points=[(int(x),int(y)) for row in reader(f) if row for x,y in [row] if x.strip().lower()!="x"]
        k,d,pts,t,edges,gaps,chosen=calculate(points,args.d,args.p)
        print("k",k,"d",d,"bound",bill(k,d,args.p))
        for i,(pt,row) in enumerate(zip(pts,t)):
            print(i,pt,row,"*" if i in chosen else "")
        print("endpoint pairs",edges)
        print("pairs with two auxiliaries and their gaps",gaps)
        print("selected zero-based positions in increasing x order",chosen)
    else:
        print("k  conjectured  estimate  cup_cap  transversal")
        for k in (6,10,20,30,50,100,200,1000):
            print(k,comb(k,3)+k,five(k),comb(k+2,3),bill(k,3))


if __name__=="__main__":
    main()

