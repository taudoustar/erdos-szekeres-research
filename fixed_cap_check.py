"""Finite checks of the integer bound and injections in 固定帽长的前两项.md.

The synthetic cases begin with ordered labels and supported edge colours.
Possible sources violating either endpoint condition are removed explicitly.
No representability or estimate for this synthetic removal is assumed.
"""
from collections import Counter, defaultdict
from bisect import bisect_right
from functools import lru_cache
from itertools import combinations, product
from math import comb
from random import Random

from fixed_cap import estimate, extra, tune_H, three


def omit(t, i):
    return t[:i]+t[i+1:]


def check_boolean(stats):
    # Every antitone Boolean rule of two arguments.
    pairs = list(product((0,1), repeat=2))
    functions = [f for f in product((0,1), repeat=4)
                 if f[0] >= f[1] >= f[3] and f[0] >= f[2] >= f[3]]
    for eqs in product(functions, repeat=3):
        stats["systems"] += 1
        if not any(all(z[i] == f[pairs.index(omit(z,i))]
                       for i,f in enumerate(eqs)) for z in product((0,1), repeat=3)):
            assert all(f[0] != f[-1] for f in eqs)
            stats["inconsistent"] += 1
    assert stats["systems"] == 216 and stats["inconsistent"] == 2


def partition(m,q,r):
    n, rem = divmod(m-q,r)
    assert n>=q
    s = [1+n*i+min(i,rem) for i in range(r+1)]
    assert s[-1] == m+1-q
    return s


def check_case(rows, m, q, r, H, rng, stats, mode):
    d = len(rows[0])
    s = partition(m,q,r)
    M = s[-1]
    budget = H+q*r
    # Here block 0 is the first block. Boundary b lies just before block b.
    def block(x):
        return bisect_right(s,x)-1
    def wall(x):
        return x-s[block(x)] < q
    def ordinary(t):
        return all(not wall(a) for a in t)
    def names(t):
        return tuple(map(block,t))
    def distinct(t):
        return len(set(t))==len(t)

    # Weighted linear extension of componentwise comparisons.
    priority = list(range(d))
    rng.shuffle(priority)
    weights = [rng.randrange(1,100) for _ in range(d)]
    if mode==0:
        t = sorted(set(rows), key=lambda v:tuple(v[j] for j in priority))
    else:
        t = sorted(set(rows), key=lambda v:sum(x*y for x,y in zip(v,weights)))
    if mode==3:
        t = sorted(set(rows)-{rows[-1]})+[rows[-1]]
    n = len(t)
    incoming = [[] for _ in t]
    C = {}
    for x,y in combinations(range(n),2):
        ok = [j for j in priority if t[x][j] < t[y][j]]
        i = ok[0] if mode<2 else rng.choice(ok)
        C[x,y] = i
        incoming[y].append((x,i))
    if mode==3:
        for i,point in enumerate(rows[-4:-1]):
            x = t.index(point)
            assert point[i]+1==rows[-1][i]
            C[x,n-1] = i
            incoming[n-1][x] = (x,i)
    stats["cases"] += 1
    stats["rows"] += n
    good = [x for x,v in enumerate(t) if sum(map(wall,v))<=1]
    ends = defaultdict(list)
    for x in good:
        if t[x][-1]>=M and distinct(names(t[x][:-1])):
            assert ordinary(t[x][:-1])
            ends[names(t[x][:-1])].append(x)

    # D[S][x][i] is a bitset of all chain sizes, in vertices. No rank oracle.
    def paths(S):
        dp = [[0]*d for _ in t]
        dp[S] = [2]*d
        for y in range(S+1,n):
            for x,i in incoming[y]:
                if x>=S:
                    dp[y][i] |= dp[x][i]<<1
            for j in range(1,d):
                dp[y][j] |= dp[y][j-1]
            for j,e in enumerate(dp[y]):
                assert e.bit_length()-1 <= max(0,t[y][j]+1-t[S][0])
        return dp
    bad = set()
    byrow = defaultdict(list)
    dp = {}
    for S in good:
        J = names(t[S][1:])
        if t[S][0]>q or not distinct(J):
            continue
        assert ordinary(t[S][1:])
        mask = paths(S)
        if any((mask[y][-1]>>(M+1)) or
               ((mask[y][-1]>>M)&1 and all(b<=a+1 for a,b in zip(t[S][1:],t[y][:-1])))
               for y in ends[J]):
            bad.add(S)
        else:
            byrow[J].append(S)
            dp[S] = mask
    stats["excluded_sources"] += len(bad)
    stats["sources"] += len(dp)
    good = [x for x in good if x not in bad]

    @lru_cache(None)
    def level(x,i,J):
        b = max([t[x][i]-q+1]+[dp[S][x][i].bit_length()-1 for S in byrow[J]])
        assert 1<=b<=M and b<=t[x][i]<b+q
        return b

    @lru_cache(None)
    def fee(x,i,J,b,p):
        # Least nonnegative theta permitting the certificate (7) or (8).
        L = level(x,i,J)
        cost = H+2
        for S in byrow[J]:
            if (dp[S][x][i]>>L)&1:
                req = max(y+(budget if j<b else 0)-a-q*b for y,a,j in zip(p,t[S][1:],J))
                cost = min(cost, max(0,req))
        return cost

    singles = []
    boundaries = {}
    fixed = {}
    for x in good:
        v = t[x]
        walls = [i for i,a in enumerate(v) if wall(a)]
        candidates = []
        if walls:
            i, = walls
            J = names(omit(v,i))
            if not distinct(J):
                if v[-1]<M:
                    fixed[x] = v
                continue
            b = block(v[i])
            u = level(x,i,J)
            if u==s[b]:
                f = fee(x,i,J,b,omit(v,i))
                assert b!=0 or f==0
                assert b!=r or f>H
                boundaries[x] = (i, sum(J), b, f)
                candidates = [k for k in (b-1,b) if 0<=k<r]
            else:
                k = b-int(u<s[b])
                assert 0<=k<r and s[k]<u<s[k+1]
                candidates = [k]
            labels = [names(v[:i])+(k,)+names(v[i+1:]) for k in candidates]
        else:
            labels = [names(v)]
        for D in labels:
            assert D==tuple(sorted(D))
            if distinct(D):
                singles.append((x,D))
            elif len(set(D))<d-1:
                assert not walls
                fixed[x] = v
        if x not in fixed:
            fixed[x] = None
    stats["candidate_distinct"] += len(singles)
    stats["wall_flags"] += len(boundaries)

    @lru_cache(None)
    def tests(x,D):
        T = tuple(level(x,i,omit(D,i)) for i in range(d))
        assert all(s[k]<=a<=s[k+1] for k,a in zip(D,T))
        functions = []
        for i,k in enumerate(D):
            J = omit(D,i)
            fs = {z:fee(x,i,J,k,tuple(a-1+y for a,y in zip(omit(T,i),z)))
                  for z in product((0,1),repeat=d-1)}
            lo,hi = fs[(0,)*(d-1)],fs[(1,)*(d-1)]
            assert min(fs.values())==lo and max(fs.values())==hi<=lo+1
            for z,h in fs.items():
                for j,c in enumerate(z):
                    if not c:
                        assert h<=fs[z[:j]+(1,)+z[j+1:]]
            functions.append((sum(J),fs,lo if lo<hi and lo<=H else None))
        assert distinct([key for key,_,_ in functions])
        return T,functions

    # Count all triple events, then take the cheapest assignment among samples.
    events = []
    for x,D in singles:
        _,fs = tests(x,D)
        live = [(key,a) for key,_,a in fs if a is not None]
        stats["critical_positions"] += len(live)
        events.extend(combinations(live,3))
    assert len(events)<=2*n*comb(d,3)
    stats["triple_events"] += len(events)
    def hits(theta):
        return sum(all(theta[key]==a for key,a in f) for f in events)
    keys = r*d+1
    if H and keys<=12 and H<=1 and events:
        space = list(product(range(H+1), repeat=keys))
        assert sum(hits(t) for t in space)*(H+1)**3==len(events)*len(space)
    theta = min([[rng.randrange(H+1) for _ in range(keys)] for _ in range(10)],key=hits)
    if hits(theta)*(H+1)**3>len(events):
        # Conditional expectation guarantees this deterministic fallback.
        cur = events
        for key in range(keys):
            def cost(choice):
                return sum((H+1)**(3-len([j for j,_ in f if j>key])) for f in cur
                           if all(choice==v for j,v in f if j==key))
            theta[key] = min(range(H+1),key=cost)
            cur = [f for f in cur if all(j!=key or v==theta[key] for j,v in f)]
    assert hits(theta)*(H+1)**3<=len(events)

    images = {}
    def put(x,v):
        assert len(v)==d and tuple(sorted(v))==v and 1<=v[0]<=v[-1]<M
        assert v not in images, (x,images.get(v),v)
        images[v] = x

    groups = defaultdict(list)
    missed = 0
    for x,raw in fixed.items():
        v = t[x]
        if raw is not None:
            put(x,raw)
            stats["unchanged"] += 1
            continue
        D = list(names(v))
        for i,u in enumerate(v):
            if not wall(u):
                continue
            if x in boundaries:
                _,key,b,f = boundaries[x]
                D[i] = b-int(theta[key]<f)
            else:
                D[i] -= int(level(x,i,omit(tuple(D),i))<s[D[i]])
        D = tuple(D)
        assert 0<=D[0]<=D[-1]<r
        if distinct(D):
            T,fs = tests(x,D)
            solutions = []
            for z in product((0,1),repeat=d):
                if all(z[i]==int(f[omit(z,i)]<=theta[key]) for i,(key,f,_) in enumerate(fs)):
                    sol = tuple(a-1+b for a,b in zip(T,z))
                    assert all(s[k]<=a<s[k+1] for k,a in zip(D,sol))
                    solutions.append(sol)
            if not solutions:
                assert sum(theta[key]==a for key,_,a in fs)>=3
                missed += 1
            else:
                put(x,rng.choice(solutions))
                stats["solved"] += 1
        else:
            i, = [h for h in range(d-1) if D[h]==D[h+1]]
            spare = v[:i]+v[i+2:]
            assert distinct(spare) and ordinary(spare)
            groups[D[i],spare].append((x,i,D))
    assert missed<=hits(theta)
    stats["no_solution"] += missed

    for (k,spare),group in groups.items():
        stats["paired_groups"] += 1
        width = s[k+1]-s[k]
        cap = comb(width+1,2)
        assert len(group)<=cap+extra(budget)
        _,i,D = group[0]
        J = omit(D,i)
        pairs = {}
        for pos,(x,c,F) in enumerate(group):
            assert i==c and D==F and J==omit(F,i+1)
            a,b = level(x,i,J),level(x,i+1,J)
            assert s[k]<=a<=b<=s[k+1]
            for y in pairs:
                col = C[y,x]
                assert i<=col<=i+1 and pairs[y][col-i]<(a,b)[col-i]
            pairs[x] = (a,b)
            if pos<cap:
                j=0
                while comb(j+2,2)<=pos:
                    j+=1
                a0,b0=s[k]+pos-comb(j+1,2),s[k]+j
                put(x,spare[:i]+(a0,b0)+spare[i:])
                stats["paired"] += 1
        assert len(set(pairs.values()))==len(group)
        # Check that a shifted red-blue path cannot join the assigned endpoints.
        best = {}
        for x,(a,b) in pairs.items():
            g = b if a==s[k] else -1
            best[x] = [g,g if a==b else -1]
            for y in pairs:
                if y>=x:
                    break
                col = C[y,x]-i
                if pairs[x][col]!=pairs[y][col]+1:
                    continue
                # Paths in these coordinates must follow levels on the active slot.
                best[x][col] = max(best[x][col],best[y][col])
                if a==b:
                    best[x][1] = max(best[x])
            if b==s[k+1]:
                assert a+budget>best[x][1]
    assert len(images)<=comb(m-q+d-1,d)
    stats["images"] += len(images)

def test():
    rng = Random(261227)
    stats = Counter()
    check_boolean(stats)
    for d in range(3,8):
        for q in range(1,d):
            for r in range(d-1, d+6):
                for m in (q*(r+1), q*(r+1)+1, 10**4+7, 10**10+9):
                    h = tune_H(m,d,q,r)
                    b = estimate(m,d,q,r,h)
                    for near in (max(0,h-1),h+1):
                        assert b.bound<=estimate(m,d,q,r,near).bound
                    if d==3:
                        three(m,q,r)
                    stats["integer_checks"] += 1
    for d in range(3,6):
        for q in range(1,d):
            for case in range(22):
                r = d+case%3
                m = q + r*(q+1+case%4) + case%r
                s = partition(m,q,r)
                rows = []
                for _ in range(100):
                    rows.append(tuple(sorted(rng.choices(range(1,m+1),k=d))))
                for _ in range(4):
                    J = sorted(rng.sample(range(r),d-1))
                    passive = [rng.randrange(s[j]+q,s[j+1]) for j in J]
                    for a in range(1,rng.randrange(m//2,m+2)):
                        rows.append(tuple(sorted(passive+[a])))
                check_case(rows,m,q,r,case%5,rng,stats,case%3)
    # A dense two-slot projection with a single outside block.
    check_case([(i,j,43) for i in range(1,42) for j in range(i,42)],
               46,1,2,0,rng,stats,0)
    # A three-cycle of genuinely antitone rules at a common vertex.
    for H in (0,1,2):
        u,v,w = 5,15,25
        delta = H+3
        rows = []
        parents = []
        for x,A in [(u,[v-1,w]),(v,[u+delta-1,w-2]),(w,[u+delta-3,v+delta-2])]:
            rows.extend(tuple(sorted([j]+A)) for j in range(1,x))
            parents.append(rows[-1])
        rows.extend(parents+[(u,v,w)])
        check_case(rows,31,1,3,H,rng,stats,3)
    assert stats["triple_events"]>=3 and stats["no_solution"]>=1
    print(dict(sorted(stats.items())))


if __name__ == "__main__":
    test()

