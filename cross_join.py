
"""十字拼接与 2^m-4 点的两组构造。须与 convex_check.py 放在同一目录。

python cross_join.py --brute
python cross_join.py --save
"""
from argparse import ArgumentParser
from csv import writer
from itertools import combinations, product
from math import gcd, comb
from pathlib import Path
from random import Random

from convex_check import lower_example, turn, max_convex, brute_check


def heights(points):
    """按横坐标算最长杯和最长帽的顶点数。"""
    s = sorted(points)
    n = len(s)
    assert len({p[0] for p in s}) == n
    if n < 2:
        return n, n
    u = [[2]*n for _ in s]
    d = [[2]*n for _ in s]
    for j in range(1,n-1):
        for k in range(j+1,n):
            for i in range(j):
                t = turn(s[i],s[j],s[k])
                assert t != 0
                f = u if t > 0 else d
                f[j][k] = max(f[j][k], f[i][j]+1)
    return max(map(max,u)),max(map(max,d))


def split(q):
    q = sorted(q)
    assert all(x for x,y in q)
    a = [p for p in q if p[0]<0]
    b = [p for p in q if p[0]>0]
    assert a and b
    return a,b


def matrix(q):
    (a,c),(b,d) = map(heights,split(q))
    return (a,b,c,d)


def predicted(p,t):
    """p 的坐标为 (x,y)，t 的坐标为 (y,x)，两个集合均按第一坐标分两半。"""
    a,b,c,d = matrix(p)
    e,f,g,h = matrix(t)
    return max(4,len(max_convex(p)),len(max_convex(t)),
               max(heights(p))+1,max(heights(t))+1,
               a+h,b+f,c+g,d+e)


def joined(p,t):
    """用正整数倍放大替代有理缩放，直接检验全部混合三元组。"""
    split(p)
    split(t)
    p,t=sorted(p),sorted(t)
    assert all(i[0]<j[0] for q in (p,t) for i,j in zip(q,q[1:]))
    k=1
    while True:
        s=[(x*k,y) for x,y in p]
        v=[(x,k*y) for y,x in t]
        if (min(abs(x) for x,y in s)>max(abs(x) for x,y in v)
            and min(abs(y) for x,y in v)>max(abs(y) for x,y in s)
            and all(turn(a,b,c)*c[1]>0 for a,b in combinations(s,2) for c in v)
            and all(turn(a,b,c)*c[0]<0 for a,b in combinations(v,2) for c in s)):
            return s+v
        k*=2


def center(q,left_size):
    s=sorted(q)
    e=s[left_size-1][0]+s[left_size][0]
    return [(2*x-e,y) for x,y in s]


def layers(m):
    """按 (7) 换坐标，返回各层。m 是 n-2。"""
    assert m>=4
    slope=(2*m-1)*4**m//2
    b=iter(lower_example(m+2))
    ans=[]
    for i in range(m+1):
        row=[]
        for _ in range(comb(m,i)):
            x,y=next(b)
            row.append((y-slope*x,-x))
        ans.append(row)
    return ans


def balanced(m):
    return sorted(p for r in layers(m)[1:-1] for p in r)


def reduced(m):
    b=layers(m)[1:-1]
    b[0].pop(0)
    b[-1].pop()
    return center([p for r in b for p in r],2**m-2*m-2)


def compress(q):
    x0,y0=q[0]
    s=[(x-x0,y-y0) for x,y in q]
    dx=gcd(*(x for x,y in s))
    dy=gcd(*(y for x,y in s))
    return [(x//dx,y//dy) for x,y in s]


def exact_examples():
    # t 中先写纵坐标，再写横坐标。
    t=[(-3,0),(-2,-1),(2,2),(3,0)]
    for m in range(4,8):
        k=m+1
        p=balanced(m)
        q=reduced(m)
        assert len(p)==2**m-2 and len(q)==2**m-4
        assert max(heights(p))<=m and max(heights(q))<=m
        assert max(matrix(q))<=m-1
        assert len(max_convex(p))<=k and len(max_convex(q))<=k
        z=joined(q,t)
        assert len(z)==2**m
        assert len(max_convex(z))==predicted(q,t)==k
        print(f"n={m+2}  B>={len(p)}  split={tuple(map(len,split(q)))}"
              f"  chains={matrix(q)}  joined={len(z)}  largest={k}")
        if m==5:
            yield compress(q),compress(z)


def other_checks():
    rng=Random(251226)
    def sample():
        while True:
            n=rng.randint(2,13)
            s=[(x,rng.randrange(-10000,10001)) for x in range(n)]
            if all(turn(a,b,c) for a,b,c in combinations(s,3)):
                return center(s,rng.randint(1,n-1))
    for _ in range(200):
        p,t=sample(),sample()
        z=joined(p,t)
        assert len(max_convex(z))==predicted(p,t)
    print("200 further checks of the formula passed.")


if __name__=='__main__':
    parser=ArgumentParser(description=__doc__)
    parser.add_argument('--save',action='store_true')
    parser.add_argument('--brute',action='store_true')
    opts=parser.parse_args()
    other_checks()
    for a,b in exact_examples():
        for q in a,b:
            assert len(max_convex(q))==6
            if opts.save:
                with Path(__file__).with_name(f'cross{len(q)}.csv').open('w',newline='') as f:
                    w=writer(f)
                    w.writerow(['x','y'])
                    w.writerows(q)
            if opts.brute:
                brute_check(q,7)

