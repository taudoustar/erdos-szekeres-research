"""Odd-subset injections and the interval criterion in 凸包区间与奇数子集.md.
Python 3.10+, standard library. Use --help for the coordinate-file interface.
"""
from argparse import ArgumentParser
from collections import Counter, defaultdict
from csv import reader
from itertools import combinations, product
from math import comb
from random import Random

from convex_check import hull, lower_example, max_convex, turn
from ray_groups import project, ray_groups, tight_codes


OBSTRUCTION = [(41, 164089), (42, 318), (70, 312), (152, 313), (178, 288),
               (219, 0), (283, 69), (338, 239), (347, 244), (350, 249),
               (436, 236), (511, 318)]


def intervals(k, need):
    """Process columns in descending order of their first coordinate."""
    out = {}
    for a, b in sorted(need, reverse=True):
        R = max([b]+[d for (c,d),(l,r) in out.items()
                     if a < c <= b < d and l > a])
        L = max(1, R-(k-1-need[a,b]))
        if L > a:
            return None
        out[a,b] = L,R
    assert check_intervals(k, need, out)
    return out


def check_intervals(k, need, out):
    for (a,b), (L,R) in out.items():
        if not (1 <= L <= a < b <= R <= k-1 and R-L+need[a,b] <= k-1):
            return False
        for (c,d), (l,r) in out.items():
            if a < c <= b < d and R < d and a < l:
                return False
    return True


def slots(d, m, t):
    return sum(comb(d-1,j-1)*comb(m,j) for j in range(1,min(d,m,t)+1))


def min_width(d, counts):
    n = 0
    m = 0
    for t, num in sorted(counts.items()):
        n += num
        while slots(d,m,t) < n:
            m += 1
    return m


def options(a,b,L,R,k):
    for j in range(1,min(b-a,k-1-R+L)+1):
        for inside in combinations(range(a+1,b),j-1):
            for outer in combinations((*range(L),*range(R+1,k)),j):
                yield tuple(sorted((a,b)+inside+outer))


def prepare(P,o,k):
    Q,X = project(P,o)
    n = len(Q)
    events = sorted(((Q[j][1]-Q[i][1])/(Q[j][0]-Q[i][0]), i,j)
                    for i,j in combinations(range(n),2))
    # a = longest cup before the first outgoing edge, b = final cup rank.
    a, b = [0]*n, [1]*n
    seen_right = [False]*n
    t = [0]*n
    for _,i,j in events:
        if not a[i]:
            a[i] = b[i]
        seen_right[i] = True
        if seen_right[j]:
            t[j] += 1
        seen_right[j] = False
        b[j] = max(b[j], b[i]+1)
    cols = defaultdict(list)
    for i in range(n):
        a[i] = a[i] or b[i]
        assert 1 <= a[i] <= b[i] <= k-1
        if a[i] != b[i]:
            cols[a[i],b[i]].append(i)
    f, z = [1]*n, [0]*n
    level = [[] for _ in range(n)]
    # Horizontal steps use the full sweep. Vertical steps use only edges
    # of the same column. z starts at zero before choosing the intervals.
    for _,i,j in events:
        if (a[i],b[i]) == (a[j],b[j]):
            assert a[i] < b[i] and a[j] < f[i]+1 and f[i] < b[i]
            z[i] = max(z[i], z[j]+1)
        new = max(f[j], f[i]+1)
        level[j] += [z[j]]*max(0,new-max(f[j],a[j]))
        f[j] = new
    assert f == b
    for i in range(n):
        assert len(level[i]) == b[i]-a[i]
        assert len(set(level[i])) <= t[i]
    for S in cols.values():
        assert len({tuple(level[i]) for i in S}) == len(S)
    cap = {u: 1+max(z[i] for i in S) for u,S in cols.items()}
    width = {u: min_width(u[1]-u[0],Counter(t[i] for i in S))
             for u,S in cols.items()}
    assert all(width[u] <= cap[u] for u in cols)
    return X, a, b, t, cols, cap, width, level


def encode(P,o,k,data=None,compressed=False):
    X,a,b,t,cols,cap,width,level = data or prepare(P,o,k)
    LR = intervals(k,width if compressed else cap)
    if LR is None:
        return None
    codes = {o:(0,)}
    for i,p in enumerate(X):
        if a[i] == b[i]:
            codes[p] = (a[i],)
    for ab,S in cols.items():
        u,v = ab
        L,R = LR[ab]
        avail = options(u,v,L,R,k)
        for i in sorted(S,key=lambda i:t[i]):
            if compressed:
                W = next(avail)
            else:
                h = level[i]
                middle = [u+j for j in range(1,len(h)) if h[j-1] != h[j]]
                outer = [(R+1+x) % k for x in set(h)]
                W = tuple(sorted([u,v]+middle+outer))
            assert u in W and v in W
            assert 2*sum(u <= x <= v for x in W) == len(W)+1
            assert all(not L <= x <= R or u <= x <= v for x in W)
            assert len(W) <= 2*t[i]+1
            codes[X[i]] = W
    assert len(codes) == len(set(codes.values())) == len(P)
    assert all(len(w)%2 and len(w)==len(set(w)) and 0 <= min(w) <= max(w) < k
               for w in codes.values())
    return codes


def geometry(P,o,k):
    """Regular hull rows and the laminar condition. Independent of encode()."""
    H = set(hull(P))
    if len(H) != k:
        return False
    _, X = project(P,o)
    boxes = []
    for j,p in enumerate(X):
        if p in H:
            continue
        bad = {(i,l) for i in range(j) for l in range(j+1,len(X))
               if turn(X[i],p,X[l]) < 0}
        left = {i for i,l in bad}
        right = {l for i,l in bad}
        if any((i,l) not in bad for i in left for l in right
               if X[i] in H or X[l] in H):
            return False
        box = {X[i] for i in left | right if X[i] in H}
        if any((B & box) and not B <= box and not box <= B for B in boxes):
            return False
        boxes.append(box)
    return True


def test_greedy():
    """Exhaust the interval choices on small instances, including failures."""
    n = 0
    for k in range(3,7):
        T = list(combinations(range(1,k),2))
        for m in range(1,min(4,len(T))+1):
            for cols in combinations(T,m):
                choices = [list(product(range(1,a+1),range(b,k))) for a,b in cols]
                for weights in product(*(range(1,k-(b-a)) for a,b in cols)):
                    need = dict(zip(cols,weights))
                    cert = intervals(k,need)
                    if cert is None:
                        assert not any(check_intervals(k,need,dict(zip(cols,W)))
                                       for W in product(*choices))
                    else:
                        assert check_intervals(k,need,cert)
                    n += 1
    print('Interval tests:',n)


def regressions():
    test_greedy()
    for k in range(3,9):
        P = lower_example(k+1)
        assert len(max_convex(P)) == k
        o = P[0]
        assert geometry(P,o,k)
        data = prepare(P,o,k)
        for small in (False,True):
            codes = encode(P,o,k,data,small)
            assert codes and all(len(w) == ray_groups(P,p) for p,w in codes.items())
            assert Counter(map(len,codes.values())) == Counter(
                {r:comb(k,r) for r in range(1,k+1,2)})
    print('Classical examples: k = 3..8, both encodings')

    P = OBSTRUCTION
    k = len(max_convex(P))
    assert len(hull(P)) == k == 6
    assert all(len(hull(Q)) < 7 for Q in combinations(P,7))
    assert tight_codes(P,k,{p:ray_groups(P,p) for p in P}) is None
    for sign,path in [(1,[1,5,6,10,11]),(1,[0,3,4,7,8,9]),(-1,[1,2,4,9])]:
        assert all(sign*turn(P[i],P[j],P[h]) > 0 for i,j,h in combinations(path,3))
    V = prepare(P,P[0],k)
    assert not geometry(P,P[0],k)
    codes = encode(P,P[0],k,V)
    assert [codes[P[i]] for i in (2,4,3,7,8,9)] == [
        (1,2,4),(1,2,3),(1,3,4),(0,3,4),(3,4,5),(0,3,5)]
    print('Twelve-point example:',intervals(k,V[5]))

    from 分开编码 import TARAB
    P = TARAB
    k = len(max_convex(P))
    assert k == 5 and [P.index(o) for o in hull(P)] == [0,14,15]
    for i,ab,w in [(0,(1,4),2),(14,(2,4),3),(15,(1,4),2)]:
        V = prepare(P,P[i],k)
        assert V[6][ab] == w > k-1-(ab[1]-ab[0])
        for small in (False,True):
            assert encode(P,P[i],k,V,small) is None
    print('Tarab AI example: all three origins fail the interval test')

    outcomes = Counter()
    g = Random(20261227)
    for _ in range(300):
        P = list(enumerate(g.sample(range(10**10),g.randrange(5,16))))
        k = len(max_convex(P))
        for o in hull(P):
            data = prepare(P,o,k)
            X,a,b,t,cols,cap,width,level = data
            for i,p in enumerate(X):
                assert ray_groups(P,p) == 2*t[i]+1
            if geometry(P,o,k):
                outcomes['laminar'] += 1
                assert intervals(k,cap) is not None
            A = encode(P,o,k,data)
            B = encode(P,o,k,data,True)
            assert not A or B
            outcomes['tested'] += 1
            outcomes['cap'] += bool(A)
            outcomes['count'] += bool(B)
    print('Random examples:',dict(outcomes))


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('file',nargs='?',help='CSV of integer coordinates, header x,y optional')
    parser.add_argument('--origin',type=int,help='1-based index of a hull vertex')
    args = parser.parse_args()
    if not args.file:
        regressions()
        return
    with open(args.file,encoding='utf-8-sig',newline='') as stream:
        P = [(int(x),int(y)) for x,y in reader(stream)
             if [x.strip().lower(),y.strip().lower()] != ['x','y']]
    if len(P) < 3:
        parser.error('At least three points required')
    k = len(max_convex(P))
    H = hull(P)
    if args.origin is not None:
        if not 1 <= args.origin <= len(P) or P[args.origin-1] not in H:
            parser.error('--origin must identify a hull vertex')
        H = [P[args.origin-1]]
    for o in H:
        V = prepare(P,o,k)
        for compressed in (False,True):
            W = encode(P,o,k,V,compressed)
            if W:
                print('k =',k,'origin =',P.index(o)+1,'test =',
                      'count' if compressed else 'cap')
                print('point,runs,odd subset')
                for i,p in enumerate(P,1):
                    print(i,ray_groups(P,p),' '.join(map(str,W[p])),sep=',')
                return
    print('No certificate for the tested projections. This does not disprove the conjecture.')


if __name__ == '__main__':
    main()
