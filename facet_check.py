"""极大凸子集两种加强版的最小反例。标准库及同目录的 convex_check.py。"""
from itertools import combinations
from collections import Counter
from convex_check import hull, turn

P9=list(enumerate([-149,149,90,34,21,-83,-70,-112,-149]))
P11=list(zip([11,12,23,25,27,31,34,35,36,42,43],
              [-477,477,116,23,-35,-146,-264,-255,-310,-471,-477]))


def test(P,r):
    gap=min(abs(turn(*X)) for X in combinations(P,3))
    assert gap>0
    n=len(P)
    h=(n+1)//2
    convex={frozenset(x) for k in range(n+1) for x in combinations(P,k)
            if len(hull(x))==k}
    family=[C for C in convex if all(C|{p} not in convex for p in P if p not in C)]
    count=Counter(map(len,family))
    assert max(count)==5
    assert count==({3:3,4:40,5:4} if n==9 else {3:6,4:51,5:27})
    L=[C for C in family if len(C)>=r]
    for k in range(n+1):
        hits=[A for A in combinations(P,k) if all(set(A)&t for t in L)]
        if hits:
            assert k==h
            break
    heights=Counter(max(len(C) for C in family if C<=set(T))
                    for T in combinations(P,h))
    assert min(heights)==r
    print("点数",n,"最小行列式绝对值",gap,"极大集",sorted(count.items()),
          "每半组内最大极大集的分布",sorted(heights.items()),
          "最小截集大小、个数",k,len(hits))



def minimum(n,h,lo):
    # Seek sets for which every h-subset contains a facet of size ≥lo.
    # Here lo=h-1. All triples with 0 first are negative.
    assert lo==h-1
    R=range(n);sig={(0,i,j):-1 for i,j in combinations(range(1,n),2)}
    def mask(t):
        return sum(1<<i for i in t)
    def up(xy):
        return sum(1<<t for t in range(1<<n) if t&xy==xy)
    all_up={mask(x):up(mask(x)) for k in range(min(4,lo),h+1)
            for x in combinations(R,k)}
    tests=[]
    for r in range(n+1):
        check=sum(1<<mask(t)for t in combinations(range(r),h))
        smaller=[(1<<mask(t),all_up[mask(t)])for t in combinations(range(r),lo)]
        large=sum(1<<mask(t)for t in combinations(range(r),h+1))
        tests.append((check,smaller,large))
    def reject(r,bad):
        if r<h:return False
        check,small,large=tests[r]
        if large&~bad:return True
        good=check&~bad
        free=check&bad
        if not free:return False
        for bit,upper in small:
            if bad&bit==0 and good&upper==0:
                free&=~upper
                if not free:return False
        return True
    count=[0]*(n+1)
    def rec(r,bad):
        count[r]+=1
        if r==n:return
        cols=list(combinations(range(1,r),2))
        def step(i,z):
            if i==len(cols):
                if not reject(r+1,z):rec(r+1,z)
                return
            b,c=cols[i]
            opts=[]
            for a in range(b):
                x,y,t=sig[a,b,c],sig[a,b,r],sig[a,c,r]
                opts.append((x,y,t,all_up[mask((a,b,c,r))]))
            for w in (1,-1):
                blocked=z
                for x,y,t,s in opts:
                    if (x!=y)+(y!=t)+(t!=w)>1:break
                    if x!=y or t!=w:blocked|=s
                else:
                    sig[b,c,r]=w
                    step(i+1,blocked)
        step(0,bad)
    rec(1,0)
    return count
if __name__=='__main__':
    test(P9,3)
    test(P11,4)
    for n,h in [(7,4),(9,5)]:
        counts=minimum(n,h,h-1)
        print("n =",n,"各层剩余转向表数",counts[1:])
        assert not counts[-1]
