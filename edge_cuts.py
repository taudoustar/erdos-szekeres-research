"""最大凸多边形的截集。只用整数坐标，Python 3.9+ 标准库。
python -B edge_cuts.py
python -B edge_cuts.py points32.csv
python -B edge_cuts.py points32.csv --limit 15 --audit
"""
from argparse import ArgumentParser
from collections import Counter
from csv import reader
from itertools import combinations
from math import comb
from random import Random

from convex_check import hull, max_convex, lower_example
from support_check import directions, SMALL, LARGE, FEEDBACK


def cycle(vertices):
    return tuple(zip(vertices, vertices[1:]+vertices[:1]))


def maximum(P, remaining):
    ids = sorted(remaining)
    return tuple(ids[j-1] for j in max_convex([P[i] for i in ids]))


def weights(P, k, events):
    """在最初的点集上固定横坐标顺序与每条边的符号数。"""
    n = len(P)
    rank = {v:i for i, v in enumerate(sorted(range(n), key=P.__getitem__))}
    return {e:max(0, 4*n-k*abs(rank[e[1]]-rank[e[0]])) for e in events}


def rooted(events, root, k, w):
    """所有含指定有向边的 k 边形。返回每条活跃边前的最少符号数。
    固定 root 的第一个符号为序列首项。正向扫描用二元组
    (已走边数, -已用符号数) 做字典序最大化。反向扫描核对补全长度。
    """
    j = events.index(root)
    order = events[j+1:]+events[:j]
    a, b = root
    best = {b:(1, -w[root])}
    before = {}
    for e in order:
        u, v = e
        if u in best:
            length, neg = best[u]
            before[e] = length+1, -neg
            best[v] = max(best.get(v, (-1, 0)), (length+1, neg-w[e]))
    assert best[a][0] == k
    suffix = {a:0}
    active = {root:0}
    for e in reversed(order):
        u, v = e
        if v in suffix:
            if e in before:
                length, cost = before[e]
                assert length+suffix[v] <= k
                if length+suffix[v] == k:
                    active[e] = cost
            suffix[u] = max(suffix.get(u, -1), 1+suffix[v])
    assert suffix[b] == k-1 and w[root] > 0
    return active


def layer(active, D, w, *, wide=False):
    """区间差分求层数。每个符号的层数是边前的最少符号数加上边内编号。
    返回一层满足 4W >= D²n 的代价、层号、两倍消去对数的下界及边集。
    """
    diff = [0]*(D+2)
    for e, cost in active.items():
        if cost < D and w[e]:
            diff[cost+1] += 1
            diff[min(D, cost+w[e])+1] -= 1
    count = [0]*(D+1)
    for j in range(1, D+1):
        count[j] = count[j-1]+diff[j]
    total = sum(count)
    prefix = 0
    choice = None
    for j in range(1, D+1):
        m = count[j]
        assert m > 0
        W = (D-j+1)*prefix + (D-1)*m + j*(total-prefix-m)
        if 4*W >= D*D*m:
            item = (-m if wide else m, -W, j)
            if choice is None or item < choice:
                choice = item
        prefix += m
    assert choice is not None
    cost, neg, j = choice
    m = abs(cost)
    hit = {e for e, cost in active.items() if cost < j <= cost+w[e]}
    assert len(hit) == m
    return m, j, -neg, hit


def cover_edges(hit):
    """每条边任选一个端点就够。此处优先选择共用的端点。"""
    edges = set(hit)
    out = set()
    while edges:
        deg = Counter(x for e in edges for x in e)
        v = max(deg, key=lambda x:(deg[x], -x))
        out.add(v)
        edges = {e for e in edges if v not in e}
    return out


def exhaustive(P, k):
    """核对用，独立逐个检查 k 元子集，返回逆时针有向边序列。"""
    label = {x:i for i, x in enumerate(P)}
    polygons = []
    for a in combinations(P, k):
        ring = hull(a)
        if len(ring) == k:
            polygons.append(cycle(tuple(label[x] for x in ring)))
    assert polygons
    return polygons


def pair_count(polygons, w):
    """同一条边的两个符号也可以形成一对。用并集避免重复。"""
    edges = set()
    pairs = set()
    for C in polygons:
        f = sorted(e for e in C if w[e])
        edges.update(f)
        pairs.update(combinations(f, 2))
    return sum(comb(w[e], 2) for e in edges)+sum(w[e]*w[f] for e, f in pairs)


def audit_round(polygons, w, a, active, D, result):
    m, j, W, cut = result
    base = {}
    rooted_count = 0
    for C in polygons:
        cost = 0
        if a not in C:
            continue
        rooted_count += 1
        i = C.index(a)
        for e in C[i:]+C[:i]:
            base[e] = min(base.get(e, cost), cost)
            cost += w[e]
        assert cost >= D and not cut.isdisjoint(C)
    assert base == active
    # 此处仅消去含选中符号的序列。真正删除端点可能额外消去其他序列。
    after = [C for C in polygons if cut.isdisjoint(C)]
    lost = pair_count(polygons, w) - pair_count(after, w)
    assert 8*lost >= 4*W >= D*D*m and rooted_count
    return lost


def transversal(P, audit=False, trace=False, wide_rounds=False):
    n = len(P)
    if n < 3:
        raise ValueError("至少需要三个点")
    events, _ = directions(P)
    remaining = set(range(n))
    ring = maximum(P, remaining)
    k = len(ring)
    w = weights(P, k, events)
    M = sum(w.values())
    D = 2*n*k
    assert k*M <= 16*n**3
    charged = 0
    log = []
    if audit:
        polygons = exhaustive(P, k)
        assert min(sum(w[e] for e in C) for C in polygons) >= D
    while len(ring) == k:
        root = max(cycle(ring), key=lambda e:w[e])
        order = [e for e in events if e[0] in remaining and e[1] in remaining]
        active = rooted(order, root, k, w)
        result = layer(active, D, w, wide=wide_rounds)
        m, j, W, cut = result
        blocked = cover_edges(cut)
        assert 0 < len(blocked) <= m and blocked <= remaining
        remaining -= blocked
        charged += m
        if audit:
            lost = audit_round(polygons, w, root, active, D, result)
            wide = layer(active, D, w, wide=True)
            if wide != result:
                audit_round(polygons, w, root, active, D, wide)
            polygons = [C for C in polygons if all(e[0] in remaining for e in C)]
        else:
            lost = None
        log.append((root, j, m, W, blocked, lost))
        if trace:
            print("轮次", len(log), "层", j, "符号数", m,
                  "移去", sorted(i+1 for i in blocked),
                  "消去对数下界", (W+1)//2,
                  "" if lost is None else "本轮仅按符号消去的对数 "+str(lost))
        ring = maximum(P, remaining)
        if audit:
            assert bool(polygons) == (len(ring) == k)
    Y = set(range(n))-remaining
    assert D*D*charged <= 4*M*(M-1)
    assert len(Y) <= charged and k**4*len(Y) <= 256*n**4
    return k, Y, len(ring), log


def test():
    rng = Random(65721)
    stats = Counter()

    def check(P):
        k, Y, s, rows = transversal(P, audit=True, wide_rounds=stats['sets']%2==1)
        assert s < k and len(Y) <= len(P)
        stats['sets'] += 1
        stats['rounds'] += len(rows)
        stats['layersize'] = max(stats['layersize'], max(row[2] for row in rows))
        stats['lost'] += sum(row[-1] for row in rows)
        return k, len(Y), s

    for P in (SMALL, LARGE, FEEDBACK, lower_example(5), lower_example(6)):
        print("样本 N,k,截集大小,剩余最大值", len(P), *check(P))
    for n in range(3, 15):
        for j in range(16):
            P = [(x, rng.randrange(-10**8, 10**8)) for x in rng.sample(range(400), n)]
            if j % 3 == 0:
                P = [(y, x) for x, y in P]
            check(P)
        check([(x, x*x) for x in range(n)])
    print("枚举及动态规划核对", dict(stats))


def main():
    if not __debug__:
        raise RuntimeError("请启用断言")
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("csv", nargs="?")
    ap.add_argument("--limit", type=int)
    ap.add_argument("--audit", action="store_true", help="穷举所有最大凸子集，建议至多 16 点")
    args = ap.parse_args()
    if args.csv is None:
        return test()
    with open(args.csv, encoding="utf-8-sig", newline="") as f:
        P = [tuple(map(int, row)) for row in reader(f) if row and row != ["x","y"]]
    P = P[:args.limit]
    k, Y, s, _ = transversal(P, audit=args.audit, trace=True)
    print("N", len(P), "最大凸子集", k, "截集大小", len(Y), "剩余最大值", s)
    print("截集编号（从 1 起）", sorted(i+1 for i in Y))


if __name__ == "__main__":
    main()
