"""极大凸子集的公共顶点。需要 Python 3.9+ 及同目录下的 convex_check.py。
下界构造和验证均只用整数。随机测试仅在生成待检点集时使用三角函数。
"""
from itertools import combinations
from math import comb, cos, lcm, pi, sin
from random import Random
from convex_check import hull, turn


def convex(P):
    return len(hull(P)) == len(P)


def cup(P):
    return all(turn(a, b, c) > 0 for a,b,c in zip(P, P[1:], P[2:]))


def three_groups(s):
    """圆上的三个小弧。用三个有理方向替代等边三角形，最后统一放大。"""
    h = 100*s
    L = [a*h+i for a in (-2, 0, 2) for i in range(s)]
    d = lcm(*(h*h+t*t for t in L))
    P = [((h*h-t*t)*(d//(h*h+t*t)), 2*h*t*(d//(h*h+t*t))) for t in L]
    assert all(x*x+y*y == d*d for x,y in P)
    P.append((0,0))
    D = [{3*s}]+[set(range(i*s,(i+1)*s)) for i in range(3)]
    return P,D


def parabolic(s):
    b = (s+2)//2
    q = s-b+1
    X = []
    left, right, Z = [], [], []
    for i in range(b):
        a = i*6*q
        left.append(set(range(len(X),len(X)+q)))
        X.extend((x,x*x) for x in range(a-2*q+1,a,2))
        Z.append(len(X))
        X.append((a,a*a+2*q))
        right.append(set(range(len(X),len(X)+q)))
        X.extend((x,x*x) for x in range(a+1,a+2*q,2))
    assert len(X)==comb(s+2,2)
    D = [set(Z)]
    for i,z in enumerate(Z):
        for side in (left[i],right[i]):
            D.append((set(Z)-{z}) | side)
    return X,D


def confirm(P,D,s,allowed):
    V=set(range(len(P)))
    assert len(P)==len(set(P)) and all(turn(*T) for T in combinations(P,3))
    assert set.union(*D)==V
    for A in D:
        assert len(A)<=s
        assert allowed([p for i,p in enumerate(P) if i not in A])
        for j in A:
            assert not allowed([p for i,p in enumerate(P) if i not in A or i==j])


def cover(n,centers,s,cyclic):
    """按原来的编号返回 b，覆盖区间之并 W 及需要保留的邻点。
    b>s 时只要求提供 s+1 个两两不交三元组。"""
    V=set(range(n))
    if not centers:
        return 0,set(),set()
    if cyclic:
        start = next((i for i in sorted(centers)
                      if (i-1)%n not in centers and (i-2)%n not in centers),None)
        trials = [start] if start is not None else sorted(centers)
    else:
        start=0
        trials=[start]
    def greedy(i):
        L=[]
        for j in range(i, i+n-2 if cyclic else n):
            if j%n in centers and (not L or j>=L[-1]+3):
                L.append(j)
        return L
    chosen = max(map(greedy,trials),key=len)
    b=len(chosen)
    if b>s:
        return b,set(),{(j+t)%n for j in chosen[:s+1] for t in (-1,0,1)}
    q=s-b+1
    if q>1 and start is None:
        assert n<=b*(2*q+1)
        return b,V,V
    W=set()
    extra=set()
    end=chosen[0]+n if cyclic else n+8
    for j,r in zip(chosen,chosen[1:]+[end]):
        delta=q>1 and r-j>=5 and ((j+2)%n if cyclic else j+2) in centers
        c=j+int(delta)
        for w in range(c-q-2,c+q+3):
            if not cyclic and not (0<=w<n):
                continue
            if abs(w-c)<=q:
                W.add(w%n)
            extra.add(w%n)
    assert len(W)<=b*(2*q+1)<=comb(s+2,2)
    return b,W,extra


def chain_tests():
    from abstract_sweeps import all_signs
    count=0
    for n in range(3,8):
        for Z in all_signs(n):
            count+=1
            centers={i for i in range(1,n-1) if Z[i-1,i,i+1]<0}
            if not centers:
                continue
            N=(1<<n)-1
            blocked=[sum(1<<i for i in t) for t,z in Z.items() if z<0]
            chains={x for x in range(1<<n) if not any(x&t==t for t in blocked)}
            relevant=[N^x for x in chains if all(x|1<<i not in chains
                         for i in range(n) if not x>>i&1)]
            for s in range(1,n-1):
                b,W,_=cover(n,centers,s,False)
                possible=sum(1<<i for i in W)
                for x in relevant:
                    if x.bit_count()<=s:
                        assert b<=s and x&possible==x
    return count


def circular_tests():
    """围绕原点的点列，按所有大小不超过 s 的删除方案逐一复算。"""
    rng=Random(9872)
    N=29
    I=range(N)
    total=shrunk=active=0
    for case in range(24):
        # 用少量径向扰动产生连续或分散的右转位置。
        dents=rng.sample(list(I),case%5)
        X=[]
        for i in I:
            t=(i+rng.uniform(-.06,.06))*2*pi/N
            r=rng.randrange(830000,985000) if i in dents else 1000000
            X.append((round(r*cos(t)),round(r*sin(t))))
        O=0,0
        assert all(turn(*T) for T in combinations(X+[O],3))
        def deep(J,s):
            return len(J)>=3*s+2 and all(turn(O,X[u],X[J[(i+s+1)%len(J)]])>0
                                         for i,u in enumerate(J))
        centers={i for i in I if turn(X[i-1],X[i],X[(i+1)%N])<0}
        for s in range(1,4):
            assert deep(list(I),s)
            b,W,T=cover(N,centers,s,True)
            J=list(I)
            for i in I:
                L=[u for u in J if u!=i]
                if deep(L,s):
                    J=L
            assert len(J)<=3*s+3
            keep=set(J)|T
            assert len(keep)<=comb(s+2,2)+7*s+3
            shrunk+=len(keep)<N
            feasible=set()
            for r in range(s+1):
                for D in combinations(I,r):
                    a=convex([X[i] for i in I if i not in D])
                    c=convex([X[i] for i in keep if i not in D])
                    assert a==c
                    total+=1
                    Y=frozenset(D)
                    if a:
                        if all((Y-{j}) not in feasible for j in D):
                            assert b<=s and Y<=W
                            active+=1
                        feasible.add(Y)
    return total,shrunk,active


if __name__=='__main__':
    for s in range(1,21):
        P,D=three_groups(s)
        confirm(P,D,s,convex)
        Q,E=parabolic(s)
        confirm(Q,E,s,cup)
        if s>=3:
            confirm(Q,E,s,convex)
    print('达到等号的删除方案检查通过，s = 1 至 20')
    print('检查过的有序符号表',chain_tests())
    print('平面删除方案、缩小点集的次数、极小方案',circular_tests())

