"""Independent checks for 多条长杯的分界次序.md. Python 3.10+, standard library.

The labels are a certificate, not necessarily the canonical labels obtained
from longest chains.  The geometry is checked using integer arithmetic.
"""
from bisect import bisect_right
from collections import Counter
from itertools import combinations, product
from random import Random
import argparse


def family(d, q, slot, copies, seed):
    """All indices in data tuples are zero-based. The requested slot is 1-based."""
    k = d - 1
    assert 1 <= slot <= k and 1 <= q <= k and k >= 2 and copies >= 1
    w = q + 6
    M = 1 + k*w
    m = M + q - 1
    A = tuple(2 + q + j*w for j in range(k))
    a = A[slot-1]
    rng = Random(seed)
    rows, paths = set(), []
    for i in range(copies):
        left = tuple(t if j == slot or not i else t + rng.randrange(3)
                     for j, t in enumerate(A, 1))
        right = tuple(t + 2*(j == slot) for j, t in enumerate(left, 1))
        path = [tuple(sorted((t,) + (left if t <= a+1 else right)))
                for t in range(1, M+1)]
        paths.append(path)
        rows.update(path)
        for p, order, step in [(path[0], range(d-1, 0, -1), 1),
                               (path[-1], range(d-1), -1)]:
            p = list(p)
            for h in order:
                p[h] += step
                rows.add(tuple(p))
    # Contrasting priorities have no effect on the prescribed paths.
    levels = list(range(1, M))
    rng.shuffle(levels)

    def group(t):
        if bisect_right(t, a) == slot+1:
            return 0
        if bisect_right(t, a+1) == slot+1:
            return 1
        return 2

    for t in rows:
        assert tuple(sorted(t)) == t and 1 <= t[0] <= t[-1] <= M
        c = bisect_right(t, a), bisect_right(t, a+1)
        assert c in (((slot+1, slot+1),), ((slot, slot+1),),
                     ((slot-1, slot-1), (slot-1, slot)))[group(t)]

    T = sorted(rows, key=lambda t: (group(t), tuple(-bisect_right(t, u) for u in levels)))
    ids = {t: i for i, t in enumerate(T)}
    n = len(T)
    G = list(map(group, T))
    U = [[0]*n for _ in T]
    C = [[0]*n for _ in T]
    W = [[0]*n for _ in T]
    for i, j in combinations(range(n), 2):
        if G[i] < G[j]:
            u, c, p = a+G[i], slot+1, M+1-G[i]
        else:
            for rank, u in enumerate(levels):
                c = bisect_right(T[i], u)
                if c != bisect_right(T[j], u):
                    assert c > bisect_right(T[j], u)
                    p = M-1-rank
                    break
            else:
                raise AssertionError('duplicate row')
        assert 1 <= c <= d and T[i][c-1] <= u < T[j][c-1]
        U[i][j], C[i][j], W[i][j] = u, c, p
    # Consecutive slopes are strictly decreasing within each U-band.
    base = 8*(n+1)**2*(M+1)
    pts = [(0, 0)]
    for i in range(n-1):
        dx = base**W[i][i+1]
        x, y = pts[-1]
        pts.append((x+dx, y+dx*((n+1)*U[i][i+1]-i)))
    return (m, M, w, a, T, C, U, W, pts,
            [[ids[t] for t in path] for path in paths])


def cert_geometry(U, W, pts, C, stats):
    """Check slope ranges for all pairs. These certify ALL triple signs at once."""
    n = len(U)
    for i, j in combinations(range(n), 2):
        p = max(W[t][t+1] for t in range(i,j))
        assert W[i][j] == p
        pivots = [t for t in range(i,j) if W[t][t+1] == p]
        assert all(U[t][t+1] == U[i][j] for t in pivots)
        dx, dy = pts[j][0]-pts[i][0], pts[j][1]-pts[i][1]
        assert dx > 0
        u = (n+1)*U[i][j]
        assert (4*(u-max(pivots))-1)*dx < 4*dy < (4*(u-min(pivots))+1)*dx
        stats['pairs'] += 1
    for i, j, l in combinations(range(n), 3):
        x, y, z = U[i][j], U[j][l], U[i][l]
        r, s, t = C[i][j], C[j][l], C[i][l]
        assert min(x,y) <= z <= max(x,y) and min(r,s) <= t <= max(r,s)
        assert x < y or r > s
    stats['triples'] += n*(n-1)*(n-2)//6


def extremes(U, d, M):
    """Increasing U is a cup and nonincreasing U is a cap, by the slope ranges."""
    n = len(U)
    edges = list(combinations(range(n), 2))
    cup = [[0]*n for _ in U]
    cap = [[0]*n for _ in U]
    for table, sign in [(cup,1),(cap,-1)]:
        # A tie allows extension in a cap and forbids extension in a cup.
        for i,j in sorted(edges, key=lambda e: (sign*U[e[0]][e[1]], -sign*e[0])):
            table[i][j] = max(table[i][j], 1)
            for x in range(i):
                if table[x][i]:
                    table[x][j] = max(table[x][j], table[x][i]+1)
    hull = max(cup[i][j]+cap[i][j] for i,j in edges)
    assert max(map(max, cup)) == M-1
    assert max(map(max, cap)) <= d
    assert hull <= M+d-2, hull
    return cup, hull


def helpers(T, M, d, w, q, west):
    """Enumerate each possible auxiliary rail from a terminal row."""
    k = d-1
    def plain(t):
        return all(1+j*w+q <= x < 1+(j+1)*w for j,x in enumerate(t))
    valid = [i for i,p in enumerate(T) if
             ((p[0]<=q and plain(p[1:])) if west else (p[-1]>=M and plain(p[:-1])))]
    rails = {i:[(i,)] for i in valid}
    for axis in (range(k,0,-1) if west else range(k)):
        for root in valid:
            new = []
            for path in rails[root]:
                i = path[-1]
                for j in valid:
                    if (j>i if west else j<i) and all(
                            a==axis or T[i][a]==T[j][a] for a in range(d)):
                        new.append(path+(j,))
            rails[root] = new
    return {i: p for i,p in rails.items() if p}


def cert_scores(d, q, slot, M, w, T, U, cup, paths, stats):
    n, k = len(T), d-1
    levels = [q]+[1+h*w for h in range(1,k)]+[M-1]
    rank = []
    for boundary in levels:
        seq = [0]*n
        for i,j in combinations(range(n),2):
            seq[i if U[i][j]<=boundary else j] += 1
        assert sorted(seq)==list(range(n))
        rank.append(seq)
    west = helpers(T,M,d,w,q,True)
    east = helpers(T,M,d,w,q,False)
    def le(x,y):
        return all(a<=b for a,b in zip(x,y))
    def scores(R, left):
        out = {}
        inside = (lambda i:T[i][1:]) if left else (lambda i:T[i][:-1])
        for i in R:
            candidates = [p if left else p[::-1] for j in R
                          if (le(inside(i),inside(j)) if left else le(inside(j),inside(i)))
                          for p in R[j]]
            best = [max((rank[h][p[k-h]],p[k-h]) for p in candidates) for h in range(k+1)]
            picked = [v for _,v in best]
            assert picked[-1 if left else 0] == i
            for h in range(1,k+1):
                a,b = picked[h],picked[h-1]
                assert a<b and levels[h-1]<U[a][b]<=levels[h]
                if left:
                    assert inside(i)[h-1]<=U[a][b]
                else:
                    assert U[a][b]<inside(i)[h-1]
            if picked[::-1] not in candidates:
                stats['mixed'] += 1
            out[i] = [a for a,_ in best]
            out[i][0],out[i][-1] = (0,1) if left else (1,0)
        for i,j in product(R,repeat=2):
            if le(inside(i),inside(j)):
                assert le(out[j],out[i]) if left else le(out[i],out[j])
        return out
    A, B = scores(west, True), scores(east, False)
    for x,y in product(west,east):
        if x<y and cup[x][y]==M-1:
            stats['matches'] += 1
            flags = [a<b for a,b in zip(A[x],B[y])]
            assert flags[0] and not flags[-1]
            for h in range(1,k+1):
                if flags[h-1] and not flags[h]:
                    assert T[x][h]+2<=T[y][h-1]
                    stats['changes'] += 1
    for path in paths:
        x,y = path[0],path[-1]
        assert x in west and y in east and cup[x][y]==M-1
        assert [U[i][j] for i,j in zip(path,path[1:])]==list(range(1,M))
        assert [b-a for a,b in zip(T[x][1:],T[y][:-1])] == [
            2*int(j==slot) for j in range(1,k+1)]
        assert [a<b for a,b in zip(A[x],B[y])] == [j<slot for j in range(k+1)]
        stats['sharp'] += 1
    stats['rails'] += sum(map(len,west.values()))+sum(map(len,east.values()))


def verify(d,q,slot,copies,seed,stats):
    m,M,w,a,T,C,U,W,pts,paths = family(d,q,slot,copies,seed)
    cert_geometry(U,W,pts,C,stats)
    cup,hull = extremes(U,d,M)
    cert_scores(d,q,slot,M,w,T,U,cup,paths,stats)
    stats['cases'] += 1
    stats['points'] += len(T)
    stats['saturated'] += int(hull==M+d-2)
    return pts, T, paths[0]


def obstruction(stats):
    # Five ordered block names. Keep all array indices zero-based in this test.
    I = range(5)
    T = list(combinations(I, 3))
    forbidden = {(0,1,4):{0,2}, (0,2,3):{1,2}, (0,2,4):{1},
                 (1,2,3):{1,2}, (1,2,4):{0}, (2,3,4):{0,2}}
    for a,b,c in product(T,repeat=3):
        if all(x<=y<=z for x,y,z in zip(a,b,c)) and all(
                c[i]<=a[i+1] for i in range(2)):
            stats['weak_arrays'] += 1
            assert any(i not in forbidden.get(t,()) for i,t in enumerate((a,b,c)))
    choices = [[v for i,v in enumerate(t) if i not in forbidden.get(t,())] for t in T]
    for selection in product(*choices):
        f = dict(zip(T,selection))
        for group in combinations(I,4):
            s = {x:f[tuple(y for y in group if y!=x)] for x in group}
            if any(s[s[s[x]]]==x for x in group):
                stats['odd_cycle'] += 1
                break
        else:
            raise AssertionError('an unexpected selector')
    assert stats['weak_arrays'] == 135 and stats['odd_cycle'] == 324


def test():
    stats = Counter()
    obstruction(stats)
    for d in range(3,7):
        for q in range(1,d):
            for h in range(1,d):
                verify(d,q,h,3,100*d+10*q+h,stats)
    print(stats)


if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--d',type=int,default=4)
    p.add_argument('--q',type=int,default=1)
    p.add_argument('--slot',type=int,default=2)
    p.add_argument('--test',action='store_true')
    args=p.parse_args()
    if args.test:
        test()
    else:
        stats=Counter()
        points, rows, path=verify(args.d,args.q,args.slot,1,1,stats)
        print(stats)
        print('path',path)
        for i,((x,y),t) in enumerate(zip(points,rows)):
            print(i, t, x, y)

