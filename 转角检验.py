"""《转角与标号》中的两个整数例子。只用 Python 标准库。
按任意两条有向边的叉积比较极角。全程无浮点三角函数。
"""
from itertools import combinations
from math import comb
from fractions import Fraction
from convex_check import max_convex, lower_example
from cyclic_labels import lengths, solve


def det(a, b):
    return a[0]*b[1]-a[1]*b[0]


def upper(a):
    return a[1] > 0 or (a[1] == 0 and a[0] > 0)


def turns(P, walk):
    edges = []
    for i, j in zip(walk, walk[1:]+walk[:1]):
        e = P[j][0]-P[i][0], P[j][1]-P[i][1]
        assert e != (0, 0)
        edges.append(e)
    def wraps(a, b):
        if upper(a) != upper(b):
            return int(upper(b))
        assert det(a,b) != 0
        return int(det(a,b)<0)
    return sum(wraps(a,b) for a,b in zip(edges, edges[1:]+edges[:1]))


def make(k, s):
    # Integer approximations of the vertices of a rotated regular polygon.
    C = {1:[(966,259),(-707,707),(-259,-966)],
         2:[(966,259),(52,999),(-934,358),(-629,-777),(545,-839)]}[s]
    r = 2*s+1
    L = s+2
    m = k-s-1
    assert k >= 2*s+6
    E = lower_example(k+1)
    lo = sum(comb(k-1,j) for j in range(L))
    P = [(10**7*x,y) for x,y in E[lo:-lo]]
    first = len(P)
    D = 10**6*m
    B = 10**12*m*D*(1+max(abs(x)+abs(y) for x,y in P))
    for x,y in C:
        u,v = 16*x+y,16*y-x
        for j in range(m):
            P.append((B*x+D*j*u-j*j*v, B*y+D*j*v+j*j*u))
    walk = [first+((h*(s+1))%r)*m+j for h in range(r) for j in (*range(m),0)]
    assert len(set(walk)) == r*m and len(walk) == r*(m+1)
    assert len(P) == 2**(k-1)-2*lo+r*m
    return P,walk


def test(P, walk, k, expected_turns):
    cert = max_convex(P)  # also checks general position
    assert len(cert) == k
    r = turns(P, walk)
    assert r == expected_turns
    W = [P[j] for j in walk]
    edges = [(a-x,b-y) for (x,y),(a,b) in zip(W,W[1:]+W[:1])]
    assert all(det(a,b)>0 for a,b in zip(edges,edges[1:]+edges[:1]))
    # Integral shear with positive determinant. Use the x order in this chart.
    A = max(y for x,y in P)-min(y for x,y in P)+1
    Z = sorted((A*x+y,y) for x,y in P)
    U, D, _ = lengths(Z)
    n = len(P)
    assert max(U[i][j]+D[i][j] for i,j in combinations(range(n),2)) == k
    F, G, positive_cycle = solve(U,D,k)
    assert positive_cycle is not None
    bound = Fraction(len(walk), r)
    # Test whether the displayed walk already attains the maximum ratio.
    plus = [[r*x for x in row] for row in U]
    minus = [[r*x for x in row] for row in D]
    a,b,loop = solve(plus,minus,len(walk))
    exact = bound
    while loop is not None:
        d = len(loop)//2
        assert len(loop) == 2*d and d > 0
        value = sum(U[x][y-n] if x < n else D[y][x-n] for x,y,_ in loop)
        assert Fraction(value,d) > exact
        exact = Fraction(value,d)
        plus = [[d*x for x in row] for row in U]
        minus = [[d*x for x in row] for row in D]
        a,b,loop = solve(plus,minus,value)
    assert all(plus[i][j] <= b[j]-a[i] <=
               (len(walk) if exact == bound else value)-minus[i][j]
               for i in range(n) for j in range(i,n))
    print(f"N={n}, max convex={k}, explicit walk={bound}, exact winding parameter={exact}")
    print("  maximum convex set, one-based indices", cert)


if __name__ == "__main__":
    test([(0,4),(1,4),(2,3),(3,3),(4,5),(5,1)], [0,2,3,4,1,2,5,3,1], 4, 2)
    test(*make(8,1),8,2)
    test(*make(10,2),10,3)

