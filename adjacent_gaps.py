"""Verify the three sign conditions and endpoint labels in 相邻凸包间隙.md.
Python 3.10+, standard library. Run without arguments for regression tests.
"""
from argparse import ArgumentParser
from collections import Counter
from csv import reader
from itertools import combinations
from random import Random

from convex_check import hull, lower_example, max_convex, turn
from cyclic_labels import lengths
from odd_boxes import OBSTRUCTION, encode
from ray_groups import project, ray_groups, tight_codes

# The first point is the origin. All other points are in projected order.
NO_L = OBSTRUCTION
NO_T = [(-1,1207),(0,437),(34,352),(54,354),(62,342),(90,0),
        (98,262),(99,263),(100,283),(284,0),(359,385),(369,437)]
NO_R = [(-1,293),(0,83),(16,25),(18,11),(19,0),(29,28),
        (36,31),(37,40),(38,39),(53,22),(57,38),(64,83)]
CROSSING = [(80,441784),(81,771),(118,654),(205,672),(234,590),
            (323,3),(325,0),(368,137),(386,195),(430,335),(470,460),(568,771)]
LONG_CAP = [(0,100000),(1,0),(2,100),(3,104),(4,107),(5,109),(6,0)]


def data(P,o):
    Q,X = project(P,o)
    # Add a finite point in place of infinity, above all lines, to the left.
    x0 = Q[0][0]-1
    y0 = 1+max(y+(Y-y)*(x0-x)/(X1-x) for (x,y),(X1,Y) in combinations(Q,2))
    U,D,_ = lengths([(x0,y0)]+Q)
    X = [o]+X
    n = len(X)
    Hset = set(hull(P))
    H = [i for i,p in enumerate(X) if p in Hset]
    m = len(H)-1
    assert H[:2] == [0,1] and H[-1] == n-1
    A = [sum(t <= x for t in H)-1 for x in range(n)]
    B = U[0]
    k = max(U[x][y]+D[x][y] for x,y in combinations(range(n),2))
    # Signs below are evaluated in the original coordinates.
    def pos(a,b,c):
        return turn(X[a],X[b],X[c]) > 0
    errors = {}
    if max(B) > m:
        errors['cup'] = max(B)
    for i in range(1,m):
        gap = range(H[i]+1,H[i+1])
        for y in gap:
            for z in range(y+1,H[i+1]+1):
                if not pos(H[i-1],y,z):
                    errors.setdefault('L',(i,H[i-1],y,z))
            for x in range(H[i]+1,y):
                for z in range(y+1,H[min(i+2,m)]+1):
                    if not pos(x,y,z) and pos(H[i],y,z):
                        errors.setdefault('T',(i,x,y,z))
                if B[y] <= m and pos(x,y,H[B[y]]):
                    errors.setdefault('R',(i,x,y,H[B[y]]))
    return X,H,A,B,U,D,k,errors


def verify(P,o,*,known_k=None,check_words=True):
    X,H,A,B,U,D,k,errors = data(P,o)
    n,m = len(X),len(H)-1
    if known_k is not None:
        assert known_k == k
    if 'cup' in errors:
        return k,errors
    assert all(B[x] == i for i,x in enumerate(H))
    if 'L' not in errors:
        for x,y in combinations(range(n),2):
            assert A[x]+U[x][y] <= B[y]
    if 'L' not in errors and 'T' not in errors:
        # No assumption R is needed for the prefix replacement.
        for j in range(1,m):
            for y in range(H[j]+1,H[j+1]):
                if j+2 <= m and turn(X[H[j]],X[y],X[H[j+2]]) > 0:
                    assert B[y] <= j+1
                for i in range(j):
                    assert U[H[i]][y]+i == B[y]
                for x in range(H[j]):
                    if A[x]+2 <= j:
                        assert U[x][y]+A[x] == B[y]
    if not errors:
        assert all(A[x]+U[x][y] <= B[y] <= A[x]+k-D[x][y]
                   for x in range(n) for y in range(x,n))
        assert n <= 2**(k-1)
        if check_words:
            codes = tight_codes(P,k,{p:ray_groups(P,p) for p in P})
            assert codes and len(set(codes)) == n
    return k,errors


def obstructions():
    for letter,P,cap,head,tail in [
        ('L',NO_L,(1,2,4,9),(3,4,7,8,9),(1,5,6,10,11)),
        ('T',NO_T,(2,3,4,8),(1,2,6,7,8),(2,5,9,10,11)),
        ('R',NO_R,(3,5,7,8),(1,2,5,6,8),(3,4,9,10,11))]:
        k,errors = verify(P,P[0],known_k=6)
        assert set(errors) == {letter} and len(hull(P)) == 6
        assert all(len(hull(T)) < 7 for T in combinations(P,7))
        assert [P[0]]+project(P,P[0])[1] == P
        for path,sign in [(cap,-1),((0,)+head,1),(tail,1)]:
            assert all(sign*turn(P[i],P[j],P[t]) > 0 for i,j,t in combinations(path,3))
        assert cap[0] == tail[0] and cap[-1] == head[-1]
        assert tight_codes(P,k,{p:ray_groups(P,p) for p in P}) is None
        print('Only',letter,'fails, first witness',errors[letter])


def tests():
    obstructions()
    k,errors = verify(CROSSING,CROSSING[0],known_k=6)
    assert not errors and not encode(CROSSING,CROSSING[0],k,compressed=True)
    k,errors = verify(LONG_CAP,LONG_CAP[0])
    assert not errors and k == len(LONG_CAP)-1 > len(hull(LONG_CAP))
    print('Two positive examples passed')
    for k in range(3,9):
        P = lower_example(k+1)
        result = verify(P,P[0],known_k=k)
        assert result == (k,{})
    print('Classical examples: k = 3..8')
    stats = Counter()
    g = Random(187403)
    for _ in range(400):
        P = list(enumerate(g.sample(range(10**10),g.randrange(5,16))))
        k = len(max_convex(P))
        for o in hull(P):
            _,e = verify(P,o,known_k=k)
            stats['tested'] += 1
            if not e:
                stats['success'] += 1
                stats['h<k'] += len(hull(P)) < k
            if not (set(e) & {'cup','L','T'}):
                stats['prefix'] += 1
    print('Random projections:',dict(stats))


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('file',nargs='?',help='CSV with integer coordinates, optional header x,y')
    parser.add_argument('--origin',type=int,help='Index of a hull vertex, starting at 1')
    args = parser.parse_args()
    if not args.file:
        tests()
        return
    with open(args.file,encoding='utf-8-sig',newline='') as f:
        P = [(int(x),int(y)) for x,y in reader(f)
             if (x.strip().lower(),y.strip().lower()) != ('x','y')]
    if len(P) < 3:
        parser.error('Need at least three points')
    k = len(max_convex(P))
    H = hull(P)
    if args.origin is not None:
        if not 1 <= args.origin <= len(P) or P[args.origin-1] not in H:
            parser.error('--origin must be a hull vertex')
        H = [P[args.origin-1]]
    for o in H:
        k,errors = verify(P,o,known_k=k)
        print('k =',k,'origin =',P.index(o)+1)
        if errors:
            print('Not certified. Failed conditions:',', '.join(errors))
            continue
        X,_,A,B,*_ = data(P,o)
        print('projected index,original row,A,B')
        for i,x in enumerate(X):
            print(i,P.index(x)+1,A[i],B[i],sep=',')
        return


if __name__ == '__main__':
    main()
