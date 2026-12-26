"""《两段长杯》中的显式上界。仅需 Python 3.9+。
python cut_bound.py 1000
"""

from math import isqrt, comb
from argparse import ArgumentParser


def budget(r, c, plus=False):
    if not r or not c:
        return 0
    b = comb(c, 2)
    # 价格从 0 起，若 plus 为真则从 1 起
    t = (isqrt(1 + 8 * (b // r)) - 1) // 2
    rest = b - r * comb(t + 1, 2)
    return min(r * c, r * (t if plus else t + 1) + rest // (t + 1))


def Z(r, c):
    return min(budget(r, c), budget(c, r))


def cut_cost(m, r):
    return sum(Z(r - i, m - r - j) for i in (0, 1) for j in (0, 1))


def saving(m, r):
    return r * (m - r) - cut_cost(m, r)


def report(m):
    if m < 3:
        raise ValueError("m 至少为 3")
    T = comb(m + 1, 3)
    B = comb(m + 1, 2)
    delta, r = max((saving(m, r), r) for r in range(2, m))
    box = (B - budget(m, m + 1, True) + 2) // 3
    # 《终点方盒》的递推同时具有各层价格的容量限制
    b = B
    used = 0
    for j in range(1, m + 1):
        take = min(b // j, m + 1 - j)
        used += take
        b -= j * take
        if take < m + 1 - j:
            break
    box = max(box, (B - used + 2) // 3)
    return (m, m + 2, r, T + m, T + B - max(0, delta), T + B - box, T + B)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("m", nargs="*", type=int)
    args = parser.parse_args()
    print("m n 切分位 猜想值 两段长杯 终点方盒 杯帽上界")
    for m in args.m or [10, 50, 100, 200, 500, 1000, 2000, 10000]:
        print(*report(m))
