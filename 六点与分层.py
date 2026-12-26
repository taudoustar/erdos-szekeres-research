"""六点判据、从内向外的扩张和半数引理的一个一般范围。

Python 3.9+。让 convex_check.py 位于同一目录，不要关闭 assert。
python 六点与分层.py --trials 500
"""
from argparse import ArgumentParser
from itertools import combinations
from random import Random
from functools import lru_cache
from convex_check import hull, turn, max_convex, lower_example


def loses_two(w):
    return all(len(hull(s)) < 5 for s in combinations(w, 5))


def six_or_delete(points):
    """输入至少六个一般位置点。返回 ('six', W) 或 ('delete', 可删除的点或 None)。"""
    p = tuple(points)
    assert len(p) >= 6 and len(p) == len(set(p))
    h = hull(p)
    inner = sorted(set(p) - set(h))
    if len(inner) <= 1:
        return "delete", (inner[0] if inner else None)
    edges = [(h[j-1],h[j]) for j in range(len(h))]
    isolated = set()
    for x,y in combinations(inner,2):
        hits = [(a,b) for a,b in edges if turn(x,y,a)*turn(x,y,b) < 0]
        assert len(hits) == 2
        s,t = map(set,hits)
        if not s & t:
            w = [x,y]+sorted(s|t)
            assert loses_two(w)
            return "six",w
        isolated.update(s&t)
    # 在三角形内部选定的两个内点，不能和直线两侧的两个三角形顶点组成凸四边形。
    if len(h) == 3:
        tri = h
    else:
        tri = next([h[j-1],h[j],h[(j+1)%len(h)]] for j in range(len(h))
                   if set(hull(inner+[h[j-1],h[j],h[(j+1)%len(h)]]))
                     == {h[j-1],h[j],h[(j+1)%len(h)]})
    for xyz in combinations(inner,3):
        w = tri + list(xyz)
        if loses_two(w):
            return "six",w
    assert len(isolated) == 1
    a, = isolated
    assert len(hull(set(p)-{a})) == len(p)-1
    return "delete",a


def in_triangle(x,a,b,c):
    u,v,w = turn(a,b,x),turn(b,c,x),turn(c,a,x)
    return min(u,v,w)>0 or max(u,v,w)<0


def price(d,cert=True):
    """证书版仅在 d=3 和 4 时使用双点扩张，再往外每轮加三个点。"""
    if d==1:
        return 4
    return max(2*d+2,3*d-2) if cert else 3*d


def make_block(points,d,cert=True):
    """从至少 (d-1)K+2 个点中取出一个至少要舍去 d 点的块。d>=2。"""
    assert d>=2
    p = list(points)
    shells = []
    for _ in range(d-2):
        h = hull(p)
        shells.append(h)
        p = sorted(set(p)-set(h))
    typ, w = six_or_delete(p)
    assert typ == "six"
    for t,h in enumerate(reversed(shells),start=3):
        if cert and t<=4:
            pair=next([u,v] for u,v in combinations(h,2)
                      if len(max_convex(w+[u,v]))<=t+2)
            w=w+pair
        else:
            a=hull(w)[0]
            tri=next(z for z in combinations(h,3) if in_triangle(a,*z))
            w=w+list(tri)
    assert len(w) == price(d,cert)
    return w


def plan(r,n,cert=True):
    """给出从 n 点取 ceil(n/2) 点的分组证明。返回 None 只表示本方法未能确定。"""
    k = r-1
    m = (n+1)//2
    target = m-(k-1)
    if target<=0:
        return ()
    # 同一组块先取大的，后取小的。每一步也可以从头尝试所有允许的大小。
    @lru_cache(None)
    def go(cost,need):
        if need<=0:
            return ()
        left=n-cost
        # 可用的最大 d。d=1 单独处理。
        upper=min(need,1+(left-2)//k,(m-cost-2)//2)
        for d in range(upper,0,-1):
            if d==1 and left<=k:
                continue
            if cost+price(d,cert)>m:
                continue
            q = go(cost+price(d,cert),need-d)
            if q is not None:
                return (d,)+q
        return None
    return go(0,target)


def half(r,points,cert=True):
    """给出所选点和每个块，余下的位置任意补齐。输入应当不含凸 r 边形。"""
    pool=sorted(points)
    m=(len(pool)+1)//2
    recipe=plan(r,len(pool),cert)
    if recipe is None:
        return None
    got=[];blocks=[]
    for d in recipe:
        if d==1:
            h=hull(pool)
            x=next(x for x in pool if x not in h)
            a,b,c=next(z for z in combinations(h,3) if in_triangle(x,*z))
            w=[x,a,b,c]
        else:
            w=make_block(pool,d,cert)
        got+=w
        blocks.append((d,w))
        pool=sorted(set(pool)-set(w))
    got+=pool[:m-len(got)]
    assert len(got)==m
    return got,blocks


def bound(r,cert=True):
    """从小到大连续适用的最大偶数规模。"""
    n=0
    while plan(r,n+1,cert) is not None:
        n+=2
    return n


def tests(trials=500):
    rng=Random(210344)
    hits=deletions=chains=0
    for _ in range(trials):
        n=rng.randrange(6,24)
        p=[]
        for x in range(n):
            while True:
                t=(x,rng.randint(-50000,50000))
                if all(turn(a,b,t) for a,b in combinations(p,2)):
                    break
            p.append(t)
        k=len(max_convex(p))
        ty,w=six_or_delete(p)
        if ty=="six":
            assert loses_two(w) and k<=n-2
            hits+=1
        else:
            assert k>=n-1
            deletions+=1
        picked=half(k+1,p)
        if picked is not None:
            a,blocks=picked
            assert len(max_convex(a))<k
            for d,w in blocks:
                assert len(max_convex(w))<=len(w)-d
                chains+=int(d>=3)
    for r in range(5,11):
        p=lower_example(r)
        m=min(len(p),bound(r))
        a,blocks=half(r,p[:m])
        assert len(max_convex(a))<=r-2
        for d,w in blocks:
            assert len(max_convex(w))<=len(w)-d
        for d in range(2,min(12,1+(len(p)-2)//(r-1))+1):
            for cert in (False,True):
                w=make_block(p,d,cert)
                assert len(max_convex(w))<=len(w)-d
                chains+=int(d>=3)
    print("random",trials,"six",hits,"delete",deletions,"blocks of size >= 8 tested",chains)


if __name__ == "__main__":
    ap=ArgumentParser(description=__doc__)
    ap.add_argument("--trials",type=int,default=500)
    args=ap.parse_args()
    tests(args.trials)
    for r in range(5,26):
        n=bound(r)
        print(r,bound(r,False),n,plan(r,n-1))
