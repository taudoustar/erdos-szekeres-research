"""支撑方向与半数引理的整数核验。Python 3.9+ 标准库，直接运行，无需 SAT 求解器。"""
from fractions import Fraction
from itertools import combinations, groupby

from convex_check import hull, turn


SMALL = [
    (0, 0), (0, 824), (188, 218), (194, 152), (199, 181),
    (213, 247), (224, 218), (228, 206), (243, 219), (251, 198),
    (357, 115), (380, 448), (826, 7),
]
LARGE = [
    (0, 4391), (294, 4605), (424, 6554), (490, 5122), (492, 5037),
    (518, 5159), (763, 6134), (803, 5706), (812, 4952), (813, 4926),
    (813, 5661), (823, 5629), (831, 6056), (3833, 2866), (6554, 0),
]


FEEDBACK = [
    (0, 0), (0, 1171), (368, 774), (376, 764), (382, 766), (382, 777),
    (388, 769), (390, 689), (411, 748), (419, 739), (431, 758), (435, 790),
    (441, 717), (549, 1139), (1171, 1104),
]


def directions(points):
    """用保向仿射变换消除竖直方向，按精确斜率比较。保留输入编号。"""
    n = len(points)
    scale = 1 + max(y for x, y in points) - min(y for x, y in points)
    q = sorted((scale*x+y, y, i) for i, (x, y) in enumerate(points))
    assert len({x for x, y, i in q}) == n
    edges = sorted((Fraction(b-y, a-x), i, j)
                   for (x, y, i), (a, b, j) in combinations(q, 2))
    blocks = []
    for slope, group in groupby(edges, key=lambda e: e[0]):
        block = [(i, j) for s, i, j in group]
        if len(set(v for pair in block for v in pair)) != 2*len(block):
            raise ValueError("存在三点共线")
        blocks.append(block)
    blocks += [[(j, i) for i, j in block] for block in blocks]
    return [e for b in blocks for e in b], [len(b) for b in blocks]


def network(n, events):
    """求最大全周长度、可停留弧和可跳转事件。节点 2e, 2e+1 是事件 e 的首、尾点。"""
    m = len(events)
    cycle = events + events
    stay = {}
    jump = {}
    wires = [[] for _ in range(n)]

    def best(x, y, first, last):
        dist = [-1]*n
        dist[x] = 0
        for u, v in cycle[first:last]:
            if dist[u] >= 0:
                dist[v] = max(dist[v], dist[u]+1)
        return dist[y]

    for e, (x, y) in enumerate(events):
        jump[e] = 1 + best(y, x, e+1, e+m)
        for i, p in enumerate((x, y)):
            wires[p].append(2*e+i)
            stay[p, e] = best(p, p, e+1, e+m+1)
    k = max(stay.values())
    assert k == max(jump.values())
    active = {pe for pe, t in stay.items() if t == k}
    switches = {e for e, t in jump.items() if t == k}
    # (起点, 终点, 跨过起始方向的次数, 容量, 原点编号或 -1)
    arcs = [(2*e, 2*e+1, 0, 2, -1) for e in sorted(switches)]
    for p, row in enumerate(wires):
        for u, v in zip(row, row[1:]+row[:1]):
            if (p, u//2) in active:
                arcs.append((u, v, int(u > v), 1, p))
    return k, active, switches, arcs


def circulation(size, arcs):
    """逐次沿正权剩余圈增广。返回原、对偶见证和上界。"""
    flow = [0]*len(arcs)
    while True:
        edges = []
        for i, (u, v, w, cap, label) in enumerate(arcs):
            if flow[i] < cap:
                edges.append((u, v, w, i, 1))
            if flow[i]:
                edges.append((v, u, -w, i, -1))
        h = [0]*size
        pred = [None]*size
        for _ in range(size):
            last = None
            for u, v, w, i, sign in edges:
                if h[v] < h[u]+w:
                    h[v] = h[u]+w
                    pred[v] = u, i, sign
                    last = v
            if last is None:
                break
        if last is None:
            break
        for _ in range(size):
            last = pred[last][0]
        v = last
        gain = 0
        while True:
            v, i, sign = pred[v]
            flow[i] += sign
            gain += sign*arcs[i][2]
            if v == last:
                break
        assert gain > 0
    return flow, h


def verify(size, arcs, flow, h):
    balance = [0]*size
    value = bound = 0
    cuts = []
    assert len(arcs) == len(flow) and len(h) == size
    for (u, v, w, cap, p), f in zip(arcs, flow):
        assert 0 <= f <= cap
        balance[u] -= f
        balance[v] += f
        value += w*f
        gap = w + h[u] - h[v]
        if p < 0:
            assert f <= 1 and gap <= 0
        if gap > 0:
            cuts.append((p, u//2))
            bound += gap*cap
    assert not any(balance) and value == bound and len(cuts) <= bound
    return value, cuts


def directional_counts(n, events, groups, active):
    state = {p: (p, e) in active for e, pair in enumerate(events) for p in pair}
    start = state.copy()
    counts = []
    e = 0
    for size in groups:
        for _ in range(size):
            for p in events[e]:
                state[p] = (p, e) in active
            e += 1
        counts.append(sum(state.values()))
    assert start == state
    return min(counts), max(counts)


def enumerate_polygons(points, k, events, active, switches):
    """独立枚举凸包，按其真实边界重建全部可用弧。"""
    ids = {p: i for i, p in enumerate(points)}
    times = {pair: i for i, pair in enumerate(events)}
    seen = set()
    jumps = set()
    polygons = []
    for s in combinations(points, k+1):
        assert len(hull(s)) < k+1
    for s in combinations(points, k):
        t = [ids[p] for p in hull(s)]
        if len(t) != k:
            continue
        polygons.append(sum(1 << p for p in t))
        for a, p, b in zip(t[-1:]+t[:-1], t, t[1:]+t[:1]):
            u, v = times[a, p], times[p, b]
            jumps.add(u)
            for e, pair in enumerate(events):
                if p in pair and (e-u) % len(events) < (v-u) % len(events):
                    seen.add((p, e))
    assert seen == active and jumps == switches
    return polygons


def minimum_hit(n, polygons):
    for r in range(n+1):
        solutions = []
        for t in combinations(range(n), r):
            mask = sum(1 << i for i in t)
            if all(mask & poly for poly in polygons):
                solutions.append(t)
        if solutions:
            return r, len(solutions), solutions[0]
    raise AssertionError("没有截集")


def check_feedback(events, active, switches, arcs):
    # 6 条弧删后无圈。反向用 11 条圈（有重数）在每条停留弧上的总用量至多 2。
    cut = {(0, 45), (9, 49), (7, 67), (12, 39), (8, 63), (10, 45)}
    assert cut <= active
    rest = [a for a in arcs if (a[4], a[0]//2) not in cut]
    size = 2*len(events)
    assert verify(size, rest, *circulation(size, rest))[0] == 0
    cycles = [
        (6, 7, 9), (1, 2, 6, 8), (3, 10, 8, 4), (5, 6, 8, 11), (6, 7, 9, 12),
        (0, 2, 5, 11, 1), (0, 3, 9, 8, 7), (2, 4, 7, 6, 5), (2, 4, 7, 6, 5),
        (3, 10, 9, 7, 4), (5, 9, 10, 12, 11),
    ]
    check_capacity(events, active, switches, cycles, 2)
    assert len(cycles) == 11
    print('minimum feedback arc count', len(cut))


def check_capacity(events, active, switches, cycles, cap):
    occupied = {pe: 0 for pe in active}
    m = len(events)
    for t in cycles:
        length = 0
        for a, p, b in zip(t[-1:]+t[:-1], t, t[1:]+t[:1]):
            u, v = events.index((a, p)), events.index((p, b))
            assert u in switches and v in switches
            length += (v-u) % m
            for e, pair in enumerate(events):
                if p in pair and (e-u) % m < (v-u) % m:
                    occupied[p, e] += 1
        assert length == m
    assert max(occupied.values()) == cap


def check_longer(events, active, switches, polygons):
    # 50 条一圈路径，每条停留弧至多经过 7 次。
    weighted = [
        ((4, 7, 9, 8, 6), 2), ((10, 12, 14, 13, 11), 3), ((10, 12, 13, 11), 1),
        ((2, 7, 8, 6), 2), ((2, 7, 8, 4), 3), ((5, 6, 8, 11, 13), 3),
        ((8, 9, 14, 10), 1), ((8, 9, 10), 1), ((8, 9, 11), 5),
        ((1, 2, 4, 6, 5), 2), ((1, 2, 6, 11, 13), 2), ((5, 8, 10), 2),
        ((5, 8, 11), 2), ((4, 12, 9, 6), 3), ((2, 4, 6, 5), 2),
        ((4, 10, 14, 11, 6), 2), ((3, 10, 4), 4), ((3, 4, 6, 5), 3),
        ((0, 14, 10, 9, 7), 1), ((0, 12, 9, 4, 3), 3), ((0, 7, 3, 2, 1), 2),
        ((0, 3, 5, 13, 1), 1),
    ]
    cycles = [t for t, mult in weighted for _ in range(mult)]
    assert len(cycles) == 50
    check_capacity(events, active, switches, cycles, 7)
    marks = {(14, 151), (5, 195), (11, 160), (7, 68), (3, 11), (1, 11), (0, 70)}
    assert marks <= active
    # 独立检查上述七条弧确实覆盖全部最大多边形。
    times = {pair: i for i, pair in enumerate(events)}
    pts = FEEDBACK
    for poly in polygons:
        t = [pts.index(p) for p in hull([q for i, q in enumerate(pts) if (poly >> i) & 1])]
        for a, p, b in zip(t[-1:]+t[:-1], t, t[1:]+t[:1]):
            i, j = times[a, p], times[p, b]
            if any(x == p and (e-i) % len(events) < (j-i) % len(events) for x, e in marks):
                break
        else:
            raise AssertionError(t)
    print('feedback >= 8, maximum-polygon arc cover <= 7')


def check(points):
    n = len(points)
    assert all(turn(a, b, c) for a, b, c in combinations(points, 3))
    events, groups = directions(points)
    k, active, switches, arcs = network(n, events)
    polygons = enumerate_polygons(points, k, events, active, switches)
    counts = directional_counts(n, events, groups, active)
    size = 2*len(events)
    flow, h = circulation(size, arcs)
    value, cuts = verify(size, arcs, flow, h)
    mask = sum(1 << p for p in {p for p, e in cuts})
    assert all(mask & t for t in polygons)
    hit = minimum_hit(n, polygons)
    assert hit[0] <= value <= counts[0]
    print('N, k, polygons, range, W, hit, count, example',
          n, k, len(polygons), counts, value, *hit)
    print('cut', sorted(cuts))
    if points == FEEDBACK:
        check_longer(events, active, switches, polygons)
    if points == SMALL:
        check_feedback(events, active, switches, arcs)
        # 下面七条弧只有六种点标号。删去它们后的网络没有任何有向圈。
        mark = {(1, 92), (6, 87), (8, 91), (8, 99), (9, 100), (11, 76), (12, 42)}
        assert mark <= active
        rest = [a for a in arcs if (a[4], a[0]//2) not in mark]
        assert verify(size, rest, *circulation(size, rest))[0] == 0
        print('merged', sorted({p for p, e in mark}))
    return k, len(polygons), counts, value, hit[:2]


if __name__ == '__main__':
    assert check(SMALL) == (5, 83, (7, 9), 7, (5, 60))
    assert check(LARGE) == (5, 246, (8, 11), 7, (7, 461))
    assert check(FEEDBACK) == (5, 194, (8, 11), 8, (7, 427))

