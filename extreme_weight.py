"""极大凸子集的权重。使用 Python 3.10+ 和 convex_check.py。"""
from itertools import combinations, product
from math import lcm
from random import Random
from convex_check import hull, turn, lower_example


def dents(k,s):
    """整数点。按横坐标排列的三元组中只有 s 个指定三元组右转。"""
    assert k>=4 and 0<=2*s<=k
    x=sorted(list(range(0,2*k,2))+[4*j+1 for j in range(s)])
    P=[(t,t*t+2*(t%2)) for t in x]
    parts=[(3*i,3*i+1,3*i+2) for i in range(s)]
    return P,parts


def arcs(n):
    """用有理参数生成圆上的 1,2,n-4 三簇点，最后加圆心。"""
    assert n>=6
    h=100*n
    L=[-2*h,0,1]+[2*h+j for j in range(n-4)]
    d=lcm(*(h*h+t*t for t in L))
    P=[((h*h-t*t)*(d//(h*h+t*t)),2*h*t*(d//(h*h+t*t))) for t in L]
    assert all(x*x+y*y==d*d for x,y in P)
    return P+[(0,0)]


def bits(T):
    return sum(1<<i for i in T)


def maximal(P):
    """从四点凸性枚举，按包含关系筛选极大解。"""
    n=len(P)
    U=(1<<n)-1
    assert len(set(P))==n and all(turn(*t) for t in combinations(P,3))
    ok=bytearray([1])*(1<<n)
    for Q in combinations(range(n),4):
        if len(hull(P[i] for i in Q))!=4:
            ok[bits(Q)]=0
    # 对每一位，同时标记由一个不合格组加上该点得到的所有组。
    for i in range(n):
        b=1<<i
        for j in range(0,1<<n,2*b):
            for x in range(j,j+b):
                ok[x+b]&=ok[x]
    F=[]
    for x in range(1<<n):
        if ok[x] and x.bit_count()>=4 and not any(ok[x|(1<<i)] for i in range(n) if not x>>i&1):
            F.append(x)
    mass=sum(3**x.bit_count() for x in F)
    assert mass<=3**n
    if n>=6 and mass<3**n:
        assert mass<=7*3**(n-2)+81
    if F:
        k=max(x.bit_count() for x in F)
        best=sum(x.bit_count()==k for x in F)
        assert best<=3**(n-k)
        if k>=5 and best<3**(n-k):
            assert 9*best<=7*3**(n-k)
    if n>=5:
        # 独立求出所有不在任何凸四点组中的三点组。
        forbid=[bits(T) for T in combinations(range(n),3)
                if not any(ok[bits(T)+(1<<i)] for i in range(n) if i not in T)]
        free=all(x&y==0 for x,y in combinations(forbid,2))
        captures=all(ok[bits(T)] or any(bits(T)&x==x for x in forbid)
                     for T in combinations(range(n),4))
        assert (mass==3**n)==(captures and free)
    return {U^x for x in F},mass


def main():
    if not __debug__:
        raise RuntimeError("请启用断言")
    num1=0
    for k in range(4,17):
        for s in range(min(16-k,k//2)+1):
            P,parts=dents(k,s)
            assert all((turn(*(P[i] for i in t))<0)==(t in parts)
                       for t in combinations(range(k+s),3))
            D,M=maximal(P)
            assert M==3**len(P) and D=={bits(t) for t in product(*parts)}
            num1+=1
    print("取等样本",num1)
    for n in range(6,17):
        D,M=maximal(arcs(n))
        assert D=={1,6,bits(range(3,n-1)),1<<(n-1)}
        assert M==7*3**(n-2)+81
    print("第二大值样本",11)
    rng=Random(68199)
    count=0
    for n in range(4,14):
        for _ in range(40):
            P=[(x,rng.randrange(-10**9,10**9)) for x in range(n)]
            maximal(P)
            count+=1
    print("随机样本",count)
    for r in range(4,7):
        P=lower_example(r)
        D,M=maximal(P)
        print("下界构造",len(P),"点，计入集合",len(D),"权重分子",M,"分母",3**len(P))


if __name__=="__main__":
    main()
