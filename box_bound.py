"""《终点方盒》公式、标号路径和计数检验。仅用 Python 3.9+ 标准库。
python box_bound.py
python box_bound.py 100 3
python box_bound.py --test
"""

from argparse import ArgumentParser
from itertools import combinations, combinations_with_replacement, product
from functools import lru_cache
from math import comb
from typing import NamedTuple


@lru_cache(None)
def F(k, M):
    if M < k:
        return 0
    if k == 1:
        return 1
    budget = sum((M - c) * F(k - 1, c) for c in range(k - 1, M))
    count = 0
    for price in range(1, M - k + 2):
        available = comb(M - price, k - 1)
        units = min(available, budget // price)
        count += units
        budget -= units * price
        if units < available:
            break
    return count


class Report(NamedTuple):
    m: int
    d: int
    n: int
    target: int
    upper: int
    cups_caps: int
    saving: int
    F: int


def bound(m, d):
    if m < 3 or d < 2:
        raise ValueError("m 必须至少为 3，d 必须至少为 2")
    M = m + d - 2
    T = comb(M, d)
    B = comb(M, d - 1)
    f = F(d - 1, M)
    saving = (B - f + d - 1) // d
    return Report(m, d, M + 1, T + comb(M - 1, d - 2), T + B - saving, T + B, saving, f)


def boxes(k, M):
    # 令 l_i 减 i-1，r_i 减 i，同步消去所有严格号
    for a in combinations_with_replacement(range(1, M - k + 1), 2 * k):
        yield (
            tuple(x + i for i, x in enumerate(a[::2])),
            tuple(x + i + 1 for i, x in enumerate(a[1::2])),
        )


def corners(u, v):
    return [r for r in product(*zip(u, v)) if len(set(r)) == len(r)]


def tag(J):
    return tuple(x - i for i, x in enumerate(J))


def intervals(x, y):
    # 所有可能边色，以及各自允许的 U 区间
    assert len(x) == len(y) and x != y
    assert all(a <= b for a, b in zip(x, y))
    return [(i, a, b - 1) for i, (a, b) in enumerate(zip(x, y), 1) if a < b]


def test_insert(m, d):
    M = m + d - 2
    rows = 0
    for I in combinations(range(2, M + 1), d - 1):
        p = [tag(sorted(I + (j,))) for j in range(1, M + 2) if j not in I]
        assert len(p) == m
        assert p[0] == (1,) + tuple(a - 1 for a in tag(I)) and p[-1] == tag(I) + (m,)
        last = 1
        for x, y in zip(p, p[1:]):
            steps = intervals(x, y)
            assert min(a for a, _, _ in steps) >= last
            last = max(a for a, _, _ in steps)
        rows += 1
    return rows


def test_paths(m, d):
    # 直接枚举每个盒、每种可能的桥边色，检查首尾及全体 U 上下界
    M = m + d - 2
    k = d - 1
    checked = 0
    for l, r in boxes(k, M):
        u, v = tag(l), tag(r)
        cells = set(map(tag, corners(l, r)))

        def start(z):
            assert z in cells and z[0] >= 2
            return (1,) + tuple(a - 1 for a in z)

        def end(z):
            assert z in cells
            return z + (m,)

        Q, x = start(v), end(u)
        for bridge in intervals(Q, x):
            h = bridge[0]
            w = v[: h - 1] + u[h - 1 :]
            chain = [start(w)]
            for j in range(k - 1, h - 2, -1):
                chain.append(start(w[:j] + v[j:]))
            assert chain[-1] == Q and len(chain) == d - h + 1
            chain.append(x)
            for j in range(h - 2, -1, -1):
                chain.append(end(u[:j] + w[j:]))
            assert chain[-1] == end(w) and len(chain) == d + 1
            steps = []
            for i, (a, b) in enumerate(zip(chain, chain[1:])):
                if i == d - h:
                    steps.append(bridge)
                else:
                    (step,) = intervals(a, b)
                    steps.append(step)
            assert [c for c, _, _ in steps] == list(range(d, 0, -1))
            assert all(a[1] >= b[2] for a, b in zip(steps, steps[1:]))
            checked += 1
    return checked


def test_families(k, M):
    # 不使用式 (6) 来判定是否含有方盒
    allsets = list(combinations(range(1, M + 1), k))
    bits = {v: 1 << i for i, v in enumerate(allsets)}
    forbidden = [sum(bits[t] for t in corners(l, r)) for l, r in boxes(k, M)]
    largest = 0
    for mask in range(1 << len(bits)):
        n = bin(mask).count("1")
        if n <= largest:
            continue
        if any(mask & f == f for f in forbidden):
            continue
        largest = n
    assert largest <= F(k, M)
    print("k M 实际最大值 F", k, M, largest, F(k, M))
    return 1 << len(bits)


def test():
    a = b = c = 0
    for m in range(3, 9):
        for d in range(2, 8):
            a += test_insert(m, d)
            b += test_paths(m, d)
            r = bound(m, d)
            assert r.target <= r.upper < r.cups_caps
    for k in range(1, 6):
        for M in range(k, 8):
            if comb(M, k) <= 20:
                c += test_families(k, M)
    print("杯路径", a, "帽路径", b, "子集族", c)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("args", type=int, nargs="*")
    parser.add_argument("--test", action="store_true")
    args = parser.parse_args()
    if args.test:
        if not __debug__:
            parser.error("检验时请勿使用 -O")
        test()
    elif args.args:
        if len(args.args) != 2:
            parser.error("例如 python box_bound.py 100 3")
        print(bound(*args.args))
    else:
        for d in (3, 4, 5):
            for m in (5, 10, 20, 50, 100):
                print(bound(m, d))
