"""Audit finite reductions and construct integer examples for the candidate list bounds.

Python >=3.10. Two small realizations of the labelled orientation data in
Table 1 of https://hexagonmath.org/pdf/2612.08913, and one modified family.
All A,B budgets below are in EDGES at t=0. One adds t to both.
"""
from argparse import ArgumentParser
from collections import Counter
from csv import writer
from hashlib import sha256
from itertools import combinations, product
from math import comb

from common_steps import extremal, labels, turn
from rotation_balls import edges, polygon


ODD = ((0,0,8,1,1,2), (17,0,5,-2,2,2), (0,17,2,-5,2,3), (1,8,3,-2,2,2),
       (4,5,4,-1,1,2), (5,5,4,-1,3,2), (14,2,1,0,2,3), (6,1,1,0,1,2))
EVEN = ((0,0,1,1,2,2), (19,0,7,-1,2,4), (0,19,3,-5,3,3), (11,2,5,-1,3,3),
        (1,3,7,-1,2,4), (4,10,1,-1,3,2), (3,8,7,-4,2,2), (8,5,2,-1,2,3))
ADJUSTED = ((0,0,8,1,1,1),)+ODD[1:]
W1 = (1,0,2,0,2,2,1,1,1,0,1,1,1,1,1,0)
W2 = (1,0,1,0,1,4,2,0,2,1,1,2,2,0,1,1)
P1 = ('24200333','21344222','41034334','22421221')
SMALL = {'odd': ('20344222','01422041','34113333','44110403'),
         'even': ('14401222','14401222','11044333','40143333')}
P2 = ('20324340','34240003','43303202','02322444')
P3 = ('24033403','20422042')
DATA = {'odd': (ODD, 7, W1, P1, 2), 'even': (EVEN, 8, W2, P2, 3),
        'adjusted': (ADJUSTED, 7, W1, P3, 1)}
DIGEST = {7:'761404d2c083500a200cbff5cc5918a1cacf53054f29359271011f3298299b17',
          8:'d20d0d5a0ebb87ecb464a8cd0ab74c3908455578b44051b3bea6b6a10b45965a'}


def side(T, i, j):
    x,y,u,v,_,_ = T[i]
    d = u*(T[j][1]-y)-v*(T[j][0]-x)
    assert d
    return d > 0


def shape(T):
    """SHA256 of a byte per increasing triple, then a byte per ordered side test."""
    values = [turn([r[:2] for r in T])(*c) for c in combinations(range(8), 3)]
    values.extend(side(T,i,j) for i in range(8) for j in range(8) if i != j)
    return sha256(bytes(values)).hexdigest()


def convex(T, Q):
    test = turn([r[:2] for r in T])
    return all(sum(test(*t) for t in combinations(f,3)) % 2 == 0
               for f in combinations(Q,4))


def choices(T, Q):
    for i in Q:
        signs = [side(T,i,j) for j in Q if j != i]
        yield (2*i,) if all(signs) else (2*i+1,) if not any(signs) else (2*i,2*i+1)


def audit(name):
    T, w, weights, patterns, b0 = DATA[name]
    assert shape(T) == DIGEST[w]
    assert all(a+b < w for *_, a,b in T)
    stats = Counter()
    H = set()
    for size in range(2,9):
        for Q in combinations(range(8), size):
            if not convex(T, Q):
                continue
            roles = tuple(choices(T, Q))
            j = sum(len(x)==1 for x in roles)
            v = size + sum(T[x[0]//2][4+x[0]%2] for x in roles if len(x)==1)
            assert j <= 2 and v <= w
            stats[v,j] += 1
            if v < w:
                continue
            for mode in ((patterns if j==2 or name!='odd' else ()) + SMALL.get(name,())):
                assert any(mode[x[0]//2]=='0' or
                           (len(x)==1 and int(mode[x[0]//2]) in (1,2+x[0]%2))
                           for x in roles)
            if j==2:
                H.update(sum(1 << l for l in e) for e in product(*roles))
    assert stats[w,2] > 0
    # Upward closure of forbidden sides. Count all 65536 subsets.
    bad = bytearray(1 << 16)
    for y in H:
        bad[y] = 1
    for i in range(16):
        p = 1 << i
        for z in range(1 << 16):
            if z & p:
                bad[z] |= bad[z ^ p]
    best = max(sum(x for i,x in enumerate(weights) if z >> i & 1)
               for z in range(1 << 16) if not bad[z])
    assert 2*best+1 == sum(weights)
    for i, (*_,a,b) in enumerate(T):
        l,r = weights[2*i:2*i+2]
        assert not l or b>=b0 or (name=='even' and b>=2)
        assert not r or a>=b0 or (name=='even' and a>=2)
        # For r_list <= t+b_min-1, choose representatives from chains
        # of lengths a+t+1 and b+t+1. The even template uses t>=1.
        t0 = int(name == 'even')
        assert a+1+t0 >= l and (not r or b+1+t0 >= l+r)
        digits = ''.join(p[i] for p in patterns)
        if name=='adjusted':
            assert ''.join(sorted(digits)) in ('04','23') or (digits=='22' and a==b==b0)
        if name=='even':
            assert (''.join(sorted(digits)) in ('0044','0234') or
                    (''.join(sorted(digits)) in ('2333','0224') and a==b==b0))
        if name=='odd':
            if i==0:
                assert digits=='2242' and a==1 and b==2
            elif i==1:
                assert digits=='4112' and a==b==2
            else:
                for d,e in (digits[:2], digits[2:]):
                    assert max(d,e)=='4' or {d,e}=={'2','3'}
    print(name, 'max centre sets at t=0 with 0/1/2 supported:',
          tuple(stats[w,j] for j in range(3)), 'side edges:', len(H),
          'weight:', best, '/', sum(weights), 'patterns: OK')


def plan(name,t):
    T, w, weights, patterns, b0 = DATA[name]
    if t==0 and name in SMALL:
        return list(SMALL[name])
    if name=='odd':
        return [patterns[0]]*(t+1)+[patterns[1]]*(t+1)+list(patterns[2:])
    return [p for p in patterns for _ in range(t+b0)]


def specifications(name,t,i,codes,a,b):
    """Return (must-be-one bit, must-be-zero bit), None means omit."""
    ops = [int(p[i]) for p in codes]
    need = len(ops)//2 - ops.count(4)
    rules = [(0,0) if op==4 else None for op in ops]
    slots = {d:[j for j,u in enumerate(ops) if u==d] for d in (1,2,3)}
    def put(d, one=-1, zero=-1):
        rules[slots[d].pop()] = (0 if one<0 else 1<<one, 0 if zero<0 else 1<<zero)
    # Opposite single requirements partition the cluster.
    while need>0 and slots[2] and slots[3]:
        put(2,one=0)
        put(3,zero=0)
        need -= 1
    if need<=0:
        return rules
    # One pass through the coordinates.
    for op, cnt in ((2,a),(3,b)):
        if len(slots[op])>=a+b and cnt>=need:
            for j in range(a+b):
                if op==2:
                    put(2,one=j)
                else:
                    put(3,zero=j)
            return rules
    assert need==1
    # The first a+1 bits contain a zero. Use the first zero.
    if slots[3] and len(slots[1])>=a:
        put(3,zero=0)
        for j in range(a):
            put(1,one=j,zero=j+1)
    elif slots[2] and len(slots[1])>=b:
        put(2,one=0)
        for j in range(b):
            put(1,one=j+1,zero=j)
    else:
        # A cyclic 10 in the first max(a,b)+1 bits.
        d=max(a,b)+1
        assert len(slots[1])>=d
        for j in range(d):
            put(1,one=j,zero=(j+1)%d)
    return rules


def make(name, t):
    """Return points, cluster indices and 0/1 membership lists."""
    assert t >= 0
    T, w, _, patterns, b0 = DATA[name]
    h = max(a+b+2*t for *_,a,b in T)
    d = 1024*16**h
    scale = 90000*d*4**h
    codes = plan(name,t)
    points, clusters, masks = [], [], []
    for i, (x,y,u,v,a,b) in enumerate(T):
        a,b = a+t,b+t
        E = extremal(a,b)
        A,B,words,_ = labels(len(E),turn(E))
        assert (A,B)==(a,b) and len(E)==comb(a+b,a)
        rules = specifications(name,t,i,codes,a,b)
        for (r,s), word in zip(E,words):
            points.append((scale*x+d*r*u-s*v,scale*y+d*r*v+s*u))
            clusters.append(i)
            pick = [int(rule is not None and (word & rule[0])==rule[0] and
                        (word & rule[1])==0) for rule in rules]
            assert 2*sum(pick)>=len(pick)
            masks.append(pick)
    return points, clusters, masks


def chi(points):
    if len(points) <= 1:
        return len(points)
    h = max(y for x,y in points)-min(y for x,y in points)+1
    P = sorted((h*x+y,y) for x,y in points)
    return polygon(len(P),edges(P))


def geometry(name, t):
    points, _, masks = make(name,t)
    k = DATA[name][1]+2*t
    assert chi(points)==k
    sizes = [chi([p for p,f in zip(points,use) if f]) for use in zip(*masks)]
    assert max(sizes) < k
    print(name, 't =', t, 'points =', len(points), 'max convex =', k,
          'list =', len(sizes), 'max after restriction =', max(sizes))


if __name__=='__main__':
    args = ArgumentParser(description=__doc__)
    args.add_argument('--deep', action='store_true')
    args.add_argument('--csv', help='optional path for integer examples')
    args.add_argument('--family', choices=DATA, default='adjusted')
    args.add_argument('--t', type=int, default=1)
    ns = args.parse_args()
    for name in DATA:
        audit(name)
        for t in range(101):
            for i, (*_,a,b) in enumerate(DATA[name][0]):
                specifications(name,t,i,plan(name,t),a+t,b+t)
        geometry(name,0)
        if ns.deep:
            geometry(name,1)
    if ns.csv:
        points, groups, masks = make(ns.family,ns.t)
        with open(ns.csv, 'w', newline='', encoding='utf-8') as f:
            wr = writer(f)
            wr.writerow(['x','y','cluster']+[f'set_{i+1}' for i in range(len(masks[0]))])
            for p, g, mask in zip(points,groups,masks):
                wr.writerow([*p,g+1,*mask])
