"""《多色格点引理》第 8 节。Python 3.9+ 标准库，使用精确整数核对。"""
from itertools import combinations, product
from math import comb

DATA = """
111000 112110 122111 222111 113222 123321
223331 233033 124303 115223 134303 144313
334001 344000 225223 235321 444000 255011
345120 445110 246211 336330 256211 166411
355222 346232 356232 455211 555222 446332
366333 456332 466333 556332 566333 666333
"""


def test():
    t = [tuple(map(int, a[:3])) for a in DATA.split()]
    h = [tuple(map(int, a[3:])) for a in DATA.split()]
    N, d, m = len(t), 3, 6
    V = range(N)
    I = range(d)
    assert N == len(set(t)) == comb(m+d-2, d)+1 == 36
    for x, H in zip(t, h):
        assert tuple(sorted(x)) == x and 1 <= x[0] <= x[-1] <= m
        for i in range(d-1):
            if x[i] == x[i+1]:
                assert H[i] <= H[i+1]
    E = list(combinations(V, 2))
    col = {}
    for a, b in E:
        col[a, b] = 1+min(i for i in I if
            t[b][i] > t[a][i] and
            (t[b][i]-t[a][i] > 1 or h[a][i] <= h[b][i]))
    assert len(col) == 630
    def cup(a, b, c):
        return col[a, b] <= col[b, c]
    # 只根据三元组恢复最长出帽和带末边限制的入杯。
    W = {}
    for a, b in reversed(E):
        W[a, b] = 1+max((W[b, c] for c in range(b+1, N)
                          if not cup(a, b, c)), default=0)
    assert W == col and max(W.values()) == d
    inc = {}
    for a, b in E:
        inc[a, b] = 2+max((inc[k, a]-1 for k in range(a)
                            if cup(k, a, b)), default=0)
    for b in V:
        for i in I:
            assert t[b][i] == max((inc[a, b] for a in range(b)
                                   if col[a, b] <= i+1), default=1)
    assert max(inc.values()) == m
    def compatible(b, a):
        return all(x <= y+1 for x, y in zip(t[b][:-1], t[a][1:]))
    back = [(b, a) for b, a in product(V, repeat=2)
            if t[b][-1] == m and t[a][0] == 1 and compatible(b, a)]
    assert back and all(h[b][-1] < h[a][0] for b, a in back)
    # 独立列出不减色六点链。允许非活动坐标跨越任意多格。
    seq = [[(1, [v])] for v in V]
    for a, b in E:
        k = col[a, b]
        for last, path in seq[a]:
            if last <= k:
                seq[b].append((k, path+[b]))
    paths = [p for group in seq for _, p in group if len(p) == m]
    assert max(len(p) for group in seq for _, p in group) == m
    assert all(not compatible(p[-1], p[0]) for p in paths)
    ends = {(p[0], p[-1]) for p in paths}
    assert (len(paths), len(ends)) == (2132, 69)
    assert [cup(*tr) for tr in combinations((0, 1, 7, 12), 3)] == [
        False, False, True, False]
    print("核对了", N, "点，", len(E), "条边。最长帽边数为", d, "最长杯点数为", m)
    print("六点杯数", len(paths), "首尾点对数", len(ends), "合格的单链数为 0。")
    print("核对了", len(back), "条返回弧，沿每一条高度都严格增加。")
    print("该标号违反四点转向条件，不能由平面点集实现。")


if __name__ == "__main__":
    test()
