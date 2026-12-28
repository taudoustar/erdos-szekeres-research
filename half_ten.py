"""用十至十三点组选择一半。仅用 Python 标准库。
python -B half_ten.py
python -B half_ten.py 8 points32.csv --limit 20
python -B half_ten.py 7 points32.csv --ten
"""
from argparse import ArgumentParser
from collections import Counter
from csv import reader
from itertools import combinations
from random import Random

from convex_check import hull, lower_example, turn
from five_eight import find8
from median_ray import size, sub, inside, find4, find6, find9, median_pair
from median_ray import plan as old_plan


LOSS = {4:1, 6:2, 8:3, 9:3, 10:4, 12:5, 13:5}


def threshold(s, L):
    G = max(10, min(2*L+2, (3*L+17)//2))
    return {4:L+1, 6:L+2, 8:(3*L+7)//2, 9:L+6, 10:G, 12:L+G-(3 if L>=25 else 2), 13:G+4}[s]


def upper(K):
    if K < 3:
        raise ValueError("要求 K 至少为 3")
    m = (115*K+7)//68
    if 68*m+24*(m%2) > 115*K+7:
        m -= 1
    return 2*m


def plan(K, m):
    if 2*m <= 3*K:
        return old_plan(K, m)
    a = 3*m-5*K+m%2
    if a >= 0:
        return [(12, a), (13, m%2), (10, (12*K-7*m-5*(m%2))//2)]
    b, j = divmod(m-K, 4)
    return [(10, b)] + ([(2*j+2, 1)] if j else [])


def check_plan(K, m):
    assert 0 < 2*m <= upper(K)
    used = saved = 0
    for s, count in plan(K, m):
        assert count >= 0
        if count:
            used += s*count
            saved += LOSS[s]*count
            assert 2*m-1-used+s >= threshold(s, K+1), (K, m, s, count)
    assert used <= m and saved == max(0, m-K), (K, m, used, saved)


def find10(P, stats=None, *, median=True, samples=128):
    """先尝试中位射线扩充和固定次序的抽样。最后的枚举保证搜索完整。"""
    P = list(P)
    if len(P) < 10 or (size(P) > 6 and len(P) < threshold(10, size(P))):
        raise ValueError("未达到十点定理所需的点数")

    def done(kind, R):
        assert len(R) == 10 and size(R) <= 6
        if stats is not None:
            stats[kind] += 1
        return R

    if len(P) == 10:
        return done('direct', P)
    H = hull(P)
    I = sub(P, H)
    if median and len(I) >= 6 and size(I) <= len(I)-2:
        R = find6(I)
        for a, b in combinations(H, 2):
            X = R+[a,b]
            B = sub(H, [a,b])
            if len(B) >= 3 and any(inside(B, q) for q in hull(X)) and size(X) <= 5:
                return done('median', X+median_pair(X, B))
    rng = Random(43801)
    for _ in range(samples):
        R = rng.sample(P, 10)
        if len(hull(R)) <= 6 and size(R) <= 6:
            return done('sample', R)
    for T in combinations(P, 10):
        if len(hull(T)) <= 6 and size(T) <= 6:
            return done('enumeration', list(T))
    raise AssertionError("没有十点组")


def take(P, s, L, stats=None):
    assert len(P) >= threshold(s, L)
    P = P[:threshold(s, L)]
    if s in (4, 6, 8, 9):
        return {4:find4, 6:find6, 8:find8, 9:find9}[s](P)
    if s == 10:
        return find10(P, stats)
    if s == 13:
        T = find4(P)
        o = sub(T, hull(T))[0]
        R = find10(sub(P, T), stats)
        for x, y in combinations(sub(T, [o]), 2):
            if size(R+[o,x,y]) <= 8:
                return R+[o,x,y]
        raise AssertionError("三点扩充未找到适用的三点组")
    assert s == 12
    H = hull(P)
    I = sub(P, H)
    d = max(0, threshold(10, L)-len(I))
    assert d <= (3 if L>=25 else 2)
    for i in range(len(H)):
        D = (H+H)[i:i+d]
        B = sub(H, D)
        if d+sum(not inside(B, q) for q in I) < 10:
            R = find10(I+D, stats)
            if stats is not None:
                stats['borrow'+str(d)] += 1
            return R+median_pair(R, B)
    raise AssertionError("借点失败")


def half(P, r, stats=None):
    K = r-2
    m = (len(P)+1)//2
    if not 0 < len(P) <= upper(K):
        raise ValueError("超出本文的点数范围")
    if size(P) > K+1:
        raise ValueError("已有指定边数的凸多边形")
    check_plan(K, m)
    available = list(P[:2*m-1])
    out = []
    for s, n in plan(K, m):
        for _ in range(n):
            R = take(available, s, K+1, stats)
            assert set(R) <= set(available) and len(R) == s and size(R) <= s-LOSS[s]
            out.extend(R)
            available = sub(available, R)
    out += available[:m-len(out)]
    assert len(out) == m and size(out) <= K
    return out


def equality(M):
    """五点段的精确整数实现。所有纵坐标乘 1000。"""
    k, d = divmod(M, 3)
    groups = [[0, 1, 0] for _ in range(k-(d==2))]
    if d == 1:
        groups.append([0])
    if d == 2:
        groups.append([0, -3, 3, 1, 0])
    P = []
    for j, group in enumerate(groups):
        x = 10*j
        end = x+len(group)-1
        for t, offset in enumerate(group):
            P.append((x+t, 1000*(x*x+t*(x+end))+offset))
    return P


def audit():
    count = 0
    for K in range(3, 1201):
        cap = upper(K)//2
        assert 68*cap+24*(cap%2) <= 115*K+7 < 68*(cap+1)+24*((cap+1)%2)
        for m in range(K+1, cap+1):
            check_plan(K, m)
            count += 1
    print("非平凡参数对", count)
    for M in range(10, 41):
        P = equality(M)
        assert all(turn(*q) for q in combinations(P, 3))
        assert len(P) == M and size(P) == (2*M+1)//3
        if M <= 14:
            for T in combinations(P, 10):
                assert any(all(turn(*s) > 0 for s in combinations(C, 3)) for C in combinations(T, 7))
    print("十点杯等号例子核验通过")
    rng = Random(321597)
    stats = Counter()
    for r in range(5, 18):
        L = r-1
        K = r-2
        P = lower_example(r)
        rng.shuffle(P)
        n = upper(K)
        S = half(P[:n], r, stats)
        print("r", r, "输入", n, "选出", len(S), "最大凸子集", size(S))
        if K >= 5:
            for s in (10, 12, 13):
                R = take(P, s, L, stats)
                assert len(R) == s and size(R) <= s-LOSS[s]
    for _ in range(60):
        n = rng.randrange(20, 33)
        P = [(i, rng.randrange(-10**9, 10**9)) for i in range(n)]
        if n >= threshold(10, size(P)):
            R = find10(P, stats)
            assert size(R) <= 6
    P = lower_example(7)[:14]
    U = find10(P, stats, median=False, samples=0)
    find10(U, stats)
    find10(P, stats, median=False)
    from math import cos, sin, pi
    H = [(round(10**15*cos(2*pi*i/25)), round(10**15*sin(2*pi*i/25)))
         for i in range(25)]
    P = H+lower_example(8)[:threshold(12, 25)-25]
    assert len(hull(P)) == size(P) == 25
    R = take(P, 12, 25, stats)
    assert len(R) == 12 and size(R) <= 7
    assert all(stats[k] for k in ('direct', 'median', 'sample', 'enumeration',
                                  'borrow0', 'borrow1', 'borrow2', 'borrow3'))
    print("十点组和借点检查", dict(stats))


def main():
    if not __debug__:
        raise RuntimeError("复验需要启用断言")
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("r", type=int, nargs="?")
    ap.add_argument("csv", nargs="?")
    ap.add_argument("--limit", type=int)
    ap.add_argument("--ten", action="store_true")
    args = ap.parse_args()
    if args.r is None:
        return audit()
    if args.r < 5 or not args.csv:
        ap.error("需要 r>=5 和坐标文件")
    with open(args.csv, encoding="utf-8-sig", newline="") as f:
        P = [tuple(map(int, row)) for row in reader(f) if row and row != ["x","y"]]
    P = P[:args.limit]
    if size(P) >= args.r:
        ap.error("已有指定边数的凸多边形")
    R = find10(P) if args.ten else half(P, args.r)
    print("编号（从1起）", sorted(P.index(q)+1 for q in R))
    print("点数", len(R), "最大凸子集", size(R))


if __name__ == "__main__":
    main()
