"""最近点对扫描。枚举所有可达状态和凸位置子集。Python 3.9+。"""
from itertools import combinations

from convex_check import hull, turn
from support_check import directions, LARGE

POINTS = [
    (-152,-137), (-19,155), (-18,151), (-16,103), (-93,-33),
    (-67,-30), (-8,-29), (-2,-25), (51,1), (-12,-42),
    (61,-14), (71,-11), (203,-89),
]


def enumerate_states(P):
    n = len(P)
    events, _ = directions(P)
    around = [[e for e in events if i in e] for i in range(n)]
    length = 2*(n-1)
    assert all(len(row) == length for row in around)
    zero = (0,)*n
    scale = max(y for x,y in P) - min(y for x,y in P) + 1
    start = tuple(sorted(range(n),key=lambda i:scale*P[i][0] + P[i][1]))
    saved = {zero:start}
    active = [zero]
    while active:
        s = active.pop()
        order = saved[s]
        last = [row[t-1] for row,t in zip(around,s)]
        first = [row[t] for row,t in zip(around,s)]
        a = frozenset(i for i,(u,v) in enumerate(last) if i==u)
        b = frozenset(i for i,(u,v) in enumerate(first) if i==u)
        yield s,order,a,b,around

        for i,(u,v) in enumerate(first):
            if i!=u or first[v]!=(u,v):
                continue
            j = order.index(u)
            assert j+1<n and order[j+1]==v
            nxt = order[:j]+(v,u)+order[j+2:]
            x = list(s)
            x[u] = (s[u]+1)%length
            x[v] = (s[v]+1)%length
            t = tuple(x)
            if t in saved:
                assert saved[t]==nxt
            else:
                saved[t]=nxt
                active.append(t)


def verify_order(P, s, order, around):
    n=len(P)
    pos = [order.index(i) for i in range(n)]
    event = {}
    for i,row in enumerate(around):
        seq = (row[s[i]:]+row[:s[i]])[:n-1]
        assert len({u+v-i for u,v in seq})==n-1
        for j,(u,v) in enumerate(seq):
            assert pos[u]<pos[v]
            event[i,u+v-i]=j
    for triple in combinations(order,3):
        sign=turn(*(P[i] for i in triple))>0
        for i in triple:
            a,b=(z for z in triple if z!=i)
            assert (event[i,a]<event[i,b])==sign


def length(P, order, S, sign):
    """以点数计。只检查链的连续三元组。"""
    end = {}
    L = [i for i in order if i in S]
    for r,i in enumerate(L):
        for j in L[r+1:]:
            end[i,j] = max([2]+[end[h,i]+1 for h in L[:r]
                                 if sign*turn(P[h],P[i],P[j])>0])
    return max(end.values(), default=len(L))


def main(P):
    n=len(P)
    assert all(turn(*t) for t in combinations(P,3))
    assert not any(len(hull(t))==6 for t in combinations(P,6))
    U=frozenset(range(n))
    pent=[frozenset(L) for L in combinations(U,5) if len(hull(P[i] for i in L))==5]
    assert pent
    def good(T):
        return all(not C.issubset(T) for C in pent)

    sides=[set(),set()]
    seen=set()
    for s,order,A,B,around in enumerate_states(P):
        seen.add(s)
        verify_order(P,s,order,around)
        sides[0].add(A)
        sides[1].add(B)
        # 上半周对应倒序，下一半周从当前次序开始。
        rev=order[::-1]
        for row,side,sign in [(rev,A,1),(rev,U-A,-1),(order,B,-1),(order,U-B,1)]:
            assert length(P,row,side,sign)<length(P,row,U,sign)

    assert all(tuple((x+n-1)%(2*n-2) for x in t) in seen for t in seen)
    print("点数",n,"状态",len(seen),"凸五点组",len(pent))
    for name,sets in zip(["上一次","下一次"],sides):
        assert all(U-T in sets for T in sets)
        ok = [T for T in sets if good(T)]
        print(name,"候选",len(sets),"合格",len(ok),
              "最大合格点数",max(map(len,ok)),"合格且过半",sum(2*len(T)>=n for T in ok))
        if P==POINTS:
            assert max(map(len,ok))==6
    h=(n+1)//2
    choices=[T for T in combinations(range(n),h) if good(T)]
    print("全部合格半数组",len(choices),"例如",choices[0])
    if P==POINTS:
        assert len(seen)==752 and len(choices)==758 and len(pent)==66


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("请启用断言")
    main(POINTS)
    main(LARGE)
