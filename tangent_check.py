"""公切线与最大多边形。有限样本的有理数核验。
求线性规划只用于生成样本证书，需要 SciPy。默认复验只用标准库。
python -B tangent_check.py
python -B tangent_check.py --solve
"""
from argparse import ArgumentParser
from collections import defaultdict
from fractions import Fraction as Q
from itertools import combinations
from pathlib import Path
from json import loads, dumps
from random import Random

from convex_check import lower_example, max_convex, turn
from support_check import directions, SMALL, LARGE, FEEDBACK
from edge_cuts import exhaustive

DATA = Path(__file__).with_name('tangent-samples.json')


def letters(P, polygons):
    """每个点按本地事件划分方向区间。用刚过左边界的方向代表该段。"""
    order, _ = directions(P)
    rank = {e:i for i, e in enumerate(order)}
    around = [[j for j, e in enumerate(order) if a in e] for a in range(len(P))]
    rows = []
    for C in polygons:
        code = []
        for i, e in enumerate(C):
            a = e[0]
            start, stop = rank[C[i-1]], rank[e]
            for j in around[a]:
                if (start <= j < stop if start < stop else j >= start or j < stop):
                    code.append((j, a))
        rows.append(tuple(sorted(code)))
        assert set(x[1] for x in code) == set(e[0] for e in C)
    return rows


def lp(rows):
    from scipy.optimize import linprog
    from scipy.sparse import coo_matrix
    keys = sorted(set().union(*map(set, rows)))
    index = {s:i for i, s in enumerate(keys)}
    I, J = zip(*((index[s], i) for i, row in enumerate(rows) for s in row))
    matrix = coo_matrix(([1]*len(I), (I,J)), shape=(len(keys),len(rows))).tocsr()
    answer = linprog([-1]*len(rows), A_ub=matrix, b_ub=[1]*len(keys), method="highs")
    if not answer.success:
        raise RuntimeError(answer.message)

    def exact(x):
        return str(Q(float(x)).limit_denominator(1000000))

    return {"mu":[[i,exact(v)] for i,v in enumerate(answer.x) if v > 1e-8],
            "w":[[j,a,exact(-v)] for (j,a),v in zip(keys,answer.ineqlin.marginals)
                 if v < -1e-8]}


def rational(rows, solution):
    mu = {i:Q(v) for i,v in solution["mu"]}
    w = {(j,a):Q(v) for j,a,v in solution["w"]}
    assert all(v > 0 for v in (*mu.values(), *w.values()))
    used = defaultdict(Q)
    for i, value in mu.items():
        for s in rows[i]:
            used[s] += value
    assert max(used.values()) <= 1
    assert all(sum(w.get(s,0) for s in row) >= 1 for row in rows)
    R = sum(mu.values())
    assert R == sum(w.values()) >= 1
    return mu, R


def exchange(rows, choices):
    def segment(x, y, row):
        i, j = row.index(x), row.index(y)
        return row[i:j] if i < j else row[i:]+row[:j]

    family = set(rows)
    total = 0
    for i,j in combinations(choices, 2):
        A, B = rows[i], rows[j]
        shared = sorted(set(A) & set(B))
        for x,y in combinations(shared,2):
            for U,V in ((A,B),(B,A)):
                merged = segment(x,y,U)+segment(y,x,V)
                assert tuple(sorted(merged)) in family
                total += 1
    return total


def crossing(P, e, f):
    a,b = (P[t] for t in e)
    c,d = (P[t] for t in f)
    return turn(a,b,c)*turn(a,b,d)<0 and turn(c,d,a)*turn(c,d,b)<0


def check_chain(P, C, mu, R, upper):
    """将上链反射到下方。逐交点查找公切线，并计入对应权重。"""
    scale = max(y for x,y in P)-min(y for x,y in P)+1
    P = [(scale*x+y, -y if upper else y) for x,y in P]
    edges = {}
    points = {}
    mass = defaultdict(Q)
    for i,v in mu.items():
        points[i] = set(x for x,y in C[i])
        edges[i] = [((y,x) if upper else (x,y)) for x,y in C[i]
                    if (P[x][0] > P[y][0]) == upper]
        for e in edges[i]:
            mass[e] += v
    assert max(mass.values()) <= 1
    cross = sum((mass[e]*mass[f] for e,f in combinations(mass,2) if crossing(P,e,f)), Q())
    charged = defaultdict(Q)
    for i,j in combinations(mu, 2):
        seen = set()
        for e in edges[i]:
            for f in edges[j]:
                if not crossing(P,e,f):
                    continue
                a,b,c,d = (P[t] for t in (*e,*f))
                v,t = abs(turn(c,d,a)),abs(turn(c,d,b))
                x0 = Q(a[0]*t+b[0]*v, t+v)
                S = points[i] | points[j]
                bridges = [(x,y) for x in S for y in S if P[x][0]<x0<P[y][0]
                           and all(turn(P[x],P[y],P[z])>=0 for z in S)]
                assert len(bridges)==1
                p,q = bridges[0]
                A,B = (i,j) if p in points[i] else (j,i)
                assert p not in points[B] and q in points[B]-points[A]
                assert (p,B) not in seen
                seen.add((p,B))
                charged[p,B] += mu[A]*mu[B]
    assert all(v <= mu[B] for (p,B),v in charged.items())
    assert cross == sum(charged.values()) <= (len(P)-len(C[0]))*R
    return sum(mass.values()), cross


def examples():
    yield "13", SMALL
    yield "15a", LARGE
    yield "15b", FEEDBACK
    yield "lower16", lower_example(6)
    rng = Random(417265)
    for i in range(12):
        n = 9+i%6
        pts = [(x,rng.randrange(-100000,100000)) for x in rng.sample(range(500),n)]
        yield "sample"+str(i),pts


def check(name, P, supplied):
    k = len(max_convex(P))
    polygons = exhaustive(P, k)
    rows = letters(P, polygons)
    sol = lp(rows) if supplied is None else supplied
    mu,R = rational(rows, sol)
    switched = exchange(rows, list(mu))
    a,x = check_chain(P, polygons, mu, R, False)
    b,y = check_chain(P, polygons, mu, R, True)
    assert a+b == k*R and k**3*R**2 <= 512*len(P)**3
    print(name, "N,k",len(P),k,"最大凸子集数",len(rows),"R",str(R),
          "交叉权",x,y,"换段",switched)
    return sol,switched


def main():
    if not __debug__:
        raise RuntimeError("请启用断言")
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("--solve",action="store_true",help="用 SciPy 重新生成证书")
    args = ap.parse_args()
    stored = {} if args.solve else loads(DATA.read_text(encoding="utf-8"))
    count = 0
    for name, P in examples():
        stored[name],m = check(name, P, None if args.solve else stored[name])
        count += m
    if args.solve:
        DATA.write_text(dumps(stored, ensure_ascii=False, indent=1)+"\n",encoding="utf-8")
    print("复验完毕，换段数",count)


if __name__ == "__main__":
    main()
