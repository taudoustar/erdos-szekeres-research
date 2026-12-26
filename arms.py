"""一般两组的构造。横向次序为 A,D,U。A 的任一割线都把 D、U 分到异侧。"""

from itertools import combinations, chain
from math import comb
from convex_check import lower_example, max_convex, brute_check
from cross_join import heights, compress
from pathlib import Path
from csv import writer


def interval(m, lo, hi):
    """从含 2^m 点的标准构造选连续若干层。"""
    start = sum(comb(m, j) for j in range(lo))
    stop = sum(comb(m, j) for j in range(hi + 1))
    return lower_example(m + 2)[start:stop]


def horizontal(points, slope=0):
    x0, y0 = points[0]
    t = 100 * (1 + max(abs(y - y0) for x, y in points))
    return [((x - x0) * t, (x - x0) * t * slope + (y - y0)) for x, y in points]


def shifted(points, x, y):
    return [(u + x, v + y) for u, v in points]


def place(K, s, core):
    """core 已按横坐标处理为一般位置，最长杯、帽均至多 K-s 点，最大凸子集至多 K 点。"""
    r = K - s
    assert 2 <= s < r
    a = horizontal(sorted(core))
    d = horizontal(interval(K - 2, s - 1, s - 1), 4)
    u = horizontal(interval(K - 2, r - 1, r - 1), -4)
    step = 100 * (1 + max(max(abs(x), abs(y)) for x, y in chain(a, d, u)))
    return a, shifted(d, 10 * step, -10 * step), shifted(u, 11 * step, 10 * step)


def example(K, s):
    return place(K, s, interval(K - 1, s, K - 1 - s))


def verify(K, s):
    r = K - s
    a, d, u = example(K, s)
    assert max(heights(a)) <= r
    assert heights(d) == (s, r) and heights(u) == (r, s)
    assert all(max(x for x, y in i) < min(x for x, y in j) for i, j in [(a, d), (d, u)])
    assert len(d) == len(u) == comb(K - 2, s - 1)
    b = d + u
    p = a + b
    assert max(heights(b)) <= r and max(heights(p)) <= K - 1
    assert len(p) == 2 * sum(comb(K - 2, i) for i in range(s - 1, K - s))
    assert len(max_convex(p)) <= K
    print(f"K={K}, s={s}  {len(a)}+{len(d)}+{len(u)}={len(p)}")
    if (K, s) == (6, 2):
        # 更小的一份整数实现。逐一核对全部 3276 个三元组。
        from convex_check import turn

        small = list(
            enumerate(
                [
                    3610,
                    3455,
                    3299,
                    3142,
                    3002,
                    2845,
                    2687,
                    2533,
                    2375,
                    2218,
                    2295,
                    2138,
                    1980,
                    1826,
                    1668,
                    1511,
                    1371,
                    1214,
                    1058,
                    903,
                    0,
                    1,
                    1,
                    0,
                    3650,
                    3649,
                    3649,
                    3650,
                ]
            )
        )
        assert all(
            turn(*a) * turn(*b) > 0
            for a, b in zip(combinations(small, 3), combinations(p, 3))
        )
        return small
    return compress(p)


if __name__ == "__main__":
    import argparse

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--save", action="store_true")
    parser.add_argument("--brute", action="store_true")
    args = parser.parse_args()
    for K in range(5, 9):
        for s in range(2, (K - 1) // 2 + 1):
            p = verify(K, s)
            if K == 6 and s == 2:
                if args.save:
                    with Path(__file__).with_name("arms28.csv").open(
                        "w", newline=""
                    ) as fp:
                        w = writer(fp)
                        w.writerow(["x", "y"])
                        w.writerows(p)
                if args.brute:
                    brute_check(p, 7)
