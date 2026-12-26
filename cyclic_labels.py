"""验证《凸多边形问题》中的格路编码引理。只用 Python 3.9+ 标准库。

python cyclic_labels.py
python cyclic_labels.py points32.csv 6
输入 CSV 为两列整数 x,y。要求横坐标互异、无三点共线。
输出按横坐标递增给点编号。程序给出整数标号或一条矛盾回路。
"""
from argparse import ArgumentParser
from csv import reader
from fractions import Fraction
from itertools import groupby, combinations
from math import comb


def lengths(points):
    """返回上、下链的边数表和分组后的斜率事件。U 表示递增，D 表示递减。"""
    n = len(points)
    if n < 2 or any(points[i][0] >= points[i+1][0] for i in range(n-1)):
        raise ValueError("请传入至少两个横坐标严格递增的点")
    slopes = sorted((Fraction(points[j][1]-points[i][1], points[j][0]-points[i][0]),i,j)
                    for i,j in combinations(range(n),2))
    U = [[0]*n for _ in range(n)]
    D = [[0]*n for _ in range(n)]
    events = []
    for _, group in groupby(slopes, key=lambda s:s[0]):
        pairs = [(i,j) for s,i,j in group]
        if len({v for pair in pairs for v in pair}) != 2*len(pairs):
            raise ValueError("检测到三点共线")
        events.append(pairs)
        for i,j in pairs:
            for h in range(i+1):
                if h==i or U[h][i]:
                    U[h][j] = max(U[h][j], U[h][i]+1)
            for h in range(j,n):
                if h==j or D[j][h]:
                    D[i][h] = max(D[i][h], 1+D[j][h])
    return U,D,events


def constraints(U,D,k,x,y):
    """每条弧 (p,q,w) 代表 potential[q] >= potential[p]+w。"""
    n = len(U)
    for i in range(n):
        for j in range(i,n):
            yield i, n+j, U[i][j]+x[i]
            yield n+j, i, D[i][j]+y[j]-k


def solve(U,D,k,x=None,y=None):
    n = len(U)
    x = [0]*n if x is None else x
    y = [0]*n if y is None else y
    if k<1 or len(x)!=n or len(y)!=n or any(type(z)!=int or z<0 for z in [*x,*y]):
        raise ValueError("k 须为正整数，权重须为非负整数，数量须与点数一致")
    edges = list(constraints(U,D,k,x,y))
    potential = [0]*(2*n)
    pred = [None]*(2*n)
    # Bellman–Ford 的最长路版本。若第 2N 轮还有严格改进，取出正权回路。
    for _ in range(2*n):
        last = None
        for p,q,w in edges:
            if potential[q] < potential[p]+w:
                potential[q] = potential[p]+w
                pred[q] = (p,q,w)
                last = q
        if last is None:
            assert all(potential[q]>=potential[p]+w for p,q,w in edges)
            return potential[:n],potential[n:],None
    for _ in range(2*n):
        last = pred[last][0]
    loop = []
    q = last
    while True:
        arc = pred[q]
        loop.append(arc)
        q = arc[0]
        if q==last:
            break
    loop.reverse()
    assert sum(w for p,q,w in loop)>0
    return None,None,loop


def normalized_word(steps,start):
    """将出发层为 start 的 k 步转换为从第 0 层观察到的 k 步。"""
    k = len(steps)
    out = [0]*k
    for offset,bit in enumerate(steps):
        period,idx = divmod(start+offset,k)
        out[idx] = bit ^ (period % 2)
    assert sum(out)%2 == 0
    return ''.join(map(str,out))


def encode(a,b,k,events,x=None,y=None):
    """给每个点生成一个编码。权重非零时，其他编码可通过置换首段的 0、1 得到。"""
    n = len(a)
    x = [0]*n if x is None else x
    y = [0]*n if y is None else y
    F = [a[i]+x[i] for i in range(n)]
    G = [b[i]+y[i] for i in range(n)]
    paths = [[1]*x[i]+[0]*y[i] for i in range(n)]
    for pairs in events:
        for i,j in pairs:
            dx = max(0,F[i]+1-F[j])
            dy = max(0,G[j]+1-G[i])
            F[j] += dx
            G[i] += dy
            paths[j].extend([1]*dx)
            paths[i].extend([0]*dy)
            assert F[i]<F[j] and G[i]>G[j]
    codes = []
    for i in range(n):
        assert F[i]<=b[i] and G[i]<=a[i]+k
        paths[i].extend([1]*(b[i]-F[i])+[0]*(a[i]+k-G[i]))
        assert len(paths[i])==k
        codes.append(normalized_word(paths[i],a[i]+b[i]))
    assert len(set(codes))==n
    return codes


def weighted_count(k,x,y):
    """含首尾两项的增强计数，要求至少两个点。"""
    return (sum(comb(k-1,t) for t in range(x[0]+1))+
            sum(comb(x[i]+y[i],x[i]) for i in range(1,len(x)-1))+
            sum(comb(k-1,t) for t in range(y[-1]+1)))


def report(points,k):
    n = len(points)
    U,D,events = lengths(sorted(points))
    size = max(U[i][j]+D[i][j] for i,j in combinations(range(n),2))
    print(f"N={n}, max convex size={size}, k={k}")
    a,b,loop = solve(U,D,k)
    if loop is None:
        print("Compatible integer labels. The bound N <= 2**(k-1) follows.")
        codes = encode(a,b,k,events)
        print("point   a   b   binary word")
        for i,code in enumerate(codes):
            print(f"{i+1:5d} {a[i]:3d} {b[i]:3d}   {code}")
    else:
        def name(p):
            return ('a' if p<n else 'b')+str(p%n+1)
        print("No compatible labels. This by itself does not refute the conjecture.")
        for p,q,w in loop:
            print(f"  {name(q)} >= {name(p)} {w:+}")
        print("Adding these inequalities gives 0 >=",sum(w for p,q,w in loop))


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("csv",nargs="?")
    parser.add_argument("k",nargs="?",type=int)
    args = parser.parse_args()
    if args.csv:
        if not args.k:
            parser.error("请给出 k，即要检验的最大凸子集大小上限")
        with open(args.csv,encoding="utf-8-sig",newline="") as fp:
            rows = [row for row in reader(fp) if row]
        if rows and [s.strip().lower() for s in rows[0]]==["x","y"]:
            rows.pop(0)
        report([(int(x),int(y)) for x,y in rows],args.k)
    else:
        report(list(enumerate([30,0,5,18,13,27,33,9])),4)
        print()
        report(list(enumerate([4,4,3,3,5,1])),4)
