"""从不凸四点组中取三点。检查临界例子，再对一般位置样本逐个试加。"""
from itertools import combinations
from random import Random
from convex_check import hull, max_convex, turn


def sharp(b):
    """返回整数坐标的 Q,A,B。所有坐标均乘同一正整数。"""
    if b<4:
        raise ValueError('b must be at least 4')
    d=100*b
    scale=2*d*d*1000
    u=scale//1000
    q=[(x*u,y*u)for x,y in ((0,0),(2,3),(4,7),(6,8))]
    a=[(2*scale+i*(scale//d),-i*(scale//(2*d))-i*i*(scale//(d*d)))
       for i in range(1,b+1)]
    return q,a,[(y,x)for x,y in a]


def value(points):
    return len(max_convex(points))


def check(b):
    q,a,c=sharp(b)
    r=a+c
    assert len(hull(q))==3
    assert all(turn(*t) for t in combinations(q+r,3))
    assert len(r)==2*b and value(r)==b
    for t in combinations(q,3):
        side=a if turn(*t)<0 else c
        assert len(hull(list(t)+side))==b+3
        assert value(list(t)+r)==b+3
    # Every triple in one cluster fails with each point in the other cluster.
    if b<=12:
        for left,right in ((a,c),(c,a)):
            assert all(len(hull((*t,p)))==3
                       for t in combinations(left,3)for p in right)


def select(r,q):
    """Return one valid triple, or None when no triple works."""
    b=value(r)
    for t in combinations(q,3):
        if value(list(t)+r)<=b+2:return t


def sample():
    rng=Random(42791)
    count=0
    for s in range(3,19):
        for _ in range(60):
            while True:
                p=[(x,rng.randrange(-50000,50001))for x in rng.sample(range(200),s+4)]
                q,r=p[:4],p[4:]
                if len(hull(q))==3 and all(turn(*t)for t in combinations(p,3)):break
            if len(r)>=2*value(r):continue
            assert select(r,q) is not None
            count+=1
    return count


if __name__=='__main__':
    for b in range(4,31):
        check(b)
    print('已核对 b=4..30 时的临界例子。')
    print('满足严格不等式的随机样本数',sample())

