"""核对《换色层与区间配对》，坐标从 1 开始。Python 3.9+ 标准库。

python -B interval_holes.py --test
python -B interval_holes.py --load interval11.csv
"""
from argparse import ArgumentParser
from csv import reader
from itertools import combinations, combinations_with_replacement
from math import comb
from pathlib import Path
from random import Random

from adjacent_check import arrows, primal
from convex_check import hull, max_convex, turn
from sign_sweeps import arrow, ranks, tables


def triangle(m):
    return set(combinations_with_replacement(range(1, m + 1), 2))


def region(m, layers):
    return {(i, j) for i, j in triangle(m) if any(i <= r <= j for r in layers)}


def interval_match(m, holes):
    """给每层选右端最小的未用区间。返回配对及未分配的层。"""
    free = set(holes)
    out = {}
    unused = []
    for i in range(1, m + 1):
        h = min((v for v in free if v[0] <= i <= v[1]),
                key=lambda v: (v[1], -v[0]), default=None)
        if h is not None:
            out[i] = h
            free.remove(h)
        else:
            unused.append(i)
    assert len(set(out.values())) == len(out)
    assert all(x <= i <= y and (x, y) in holes for i, (x, y) in out.items())
    return out, unused


def turns(points):
    assert all(x[0] < y[0] for x, y in zip(points, points[1:]))
    z = {}
    for q in combinations(range(len(points)), 3):
        v = turn(*(points[i] for i in q))
        assert v
        z[q] = 1 if v > 0 else -1
    return z


def no_common(z, n, m):
    """逐对端点求最长杯，再检查是否存在同端两边帽。"""
    for x in range(n):
        up = {}
        for y in range(x + 1, n):
            up[x, y] = 1
            for u in range(x + 1, y):
                t = max((up[v, u] for v in range(x, u) if z[v, u, y] > 0), default=0)
                up[u, y] = t + 1 if t else 0
            if max(up[u, y] for u in range(x, y)) == m - 1:
                if any(z[x, u, y] < 0 for u in range(x + 1, y)):
                    return False
    return True


def check_signs(z, n, all_sets=False):
    # 只保留最长帽恰有两条边的表，用实际最长杯设定 m。
    _, d = arrow(z, n, -1)
    if max(d.values()) != 2:
        return None
    m, k, labels, *_ = ranks(z, n)
    if m < 3 or not no_common(z, n, m):
        return None
    assert k == 2
    holes = triangle(m) - set(labels)
    match, free = interval_match(m, holes)
    assert len(free) <= 1
    if all_sets:
        for p in range(1, 1 << m):
            a = [i + 1 for i in range(m) if (p >> i) & 1]
            assert len(holes & region(m, a)) >= len(a) - 1
    return m, labels, holes, match, free


def direct(m, holes):
    """每个切口只尝试两条极端链，列出这些链上的缺格。"""
    out = {}
    for i in range(2, m + 1):
        a = [(j, i - 1) for j in range(1, i)]
        b = [(i, j) for j in range(i, m + 1)]
        out[i] = holes & (set(a + b) | {(1, m)})
    return out


def sample(path, fixed=False):
    with path.open(encoding="utf-8-sig", newline="") as s:
        points = [tuple(map(int, t)) for t in reader(s) if t and t != ["x", "y"]]
    z = turns(points)
    r = check_signs(z, len(points))
    if r is None:
        raise ValueError("要求最长帽有两条边，最长杯至少两条边，且与两边帽不能共用首尾")
    m, labels, holes, match, free = r
    fail = direct(m, holes)
    print("m =", m, "标号", labels)
    print("缺格", sorted(holes), "直接选法", fail)
    print("配对", match, "未配层", free)
    if fixed:
        assert (len(points), m, len(holes)) == (11, 5, 4)
        assert fail[3] == fail[5] == {(3, 4)}
        assert len(max_convex(points)) == 5
        assert all(len(hull(q)) < 6 for q in combinations(points, 6))
        print("逐个检查六点子集", comb(len(points), 6))


def test():
    total = real = selected = 0
    for m in range(3, 10):
        old = sorted((4**i + 4**j, 16**i + 16**j) for i, j in combinations(range(m), 2))
        p = old + [(4**m, 64**m)]
        r, labels, holes, _, _ = check_signs(turns(p), len(p), True)
        assert r == m and labels[-1] == (1, m)
        assert holes == {(i, m) for i in range(2, m + 1)}
    print("前段等号构造 m = 3, ..., 9")
    for n in range(3, 8):
        for z in tables(n):
            real += 1
            if check_signs(z, n, True):
                selected += 1
    print("四点条件表、符合假设的表", real, selected)
    # 遍历每组非空换色层，令区域外的格子全部不可用。
    # 区域内至多删除 |D|-1 格，允许其中一部分原本为可用格。
    rng = Random(230729)
    for m in range(2, 5):
        all_tags = triangle(m)
        c = 0
        for bits in range(1, 1 << m):
            levels = [i + 1 for i in range(m) if (bits >> i) & 1]
            inside = region(m, levels)
            closed = all_tags - inside
            tests = [closed | set(u) for r in range(len(levels)) for u in combinations(sorted(inside), r)]
            for pattern in range(1 << (m - 1) ** 2):
                U, D = arrows(m, pattern)
                for holes in tests:
                    assert primal(m, U, D, holes)
                    c += 1
        total += c
        print("m、局部路径测试", m, c)
    for m in range(5, 16):
        choices = range(1, m + 1)
        all_tags = triangle(m)
        for _ in range(250):
            a = rng.sample(choices, rng.randint(1, m))
            inside = region(m, a)
            omit = set(rng.sample(sorted(inside), rng.randrange(len(a))))
            U, D = arrows(m, rng.getrandbits((m - 1) ** 2))
            assert primal(m, U, D, (all_tags - inside) | omit)
            total += 1
    print("局部路径测试合计", total)


def main():
    if not __debug__:
        raise RuntimeError("请保留断言")
    p = ArgumentParser(description=__doc__)
    p.add_argument("--load", type=Path)
    p.add_argument("--test", action="store_true")
    a = p.parse_args()
    sample(a.load or Path(__file__).with_name("interval11.csv"), a.load is None)
    if a.test:
        test()


if __name__ == "__main__":
    main()
