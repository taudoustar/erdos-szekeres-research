"""复核《外侧两组》的形状数量和 28 点例子。仅用标准库和同目录脚本。
三个小规模分组的归谬证书另见 outer28-proof.zip。
"""

from itertools import product, combinations
from pathlib import Path
from csv import reader
from convex_check import turn, max_convex
from cross_join import heights

SHAPES = [(a, b, c) for a, b, c in product(range(4), repeat=3) if a >= b >= c]


def check():
    def width(s):
        return sum(t > 0 for t in s)

    def count(test):
        return sum(bool(test(s)) for s in SHAPES)

    def sub(shape):
        return count(lambda p: all(x <= y for x, y in zip(p, shape)))

    assert len(SHAPES) == 20
    assert sub((3, 1, 0)) == 7 and sub((3, 1, 1)) == 10
    assert count(lambda s: s[0] <= 2 or s[2] >= 1) == 16
    assert count(lambda s: s[0] <= 1 or s[2] >= 1) == 13
    assert count(lambda s: s[0] <= 2 and width(s) <= 2) == 6
    assert count(lambda s: s[0] == 3 and width(s) == 3) == 6
    assert (
        max(a + (14 if a <= 13 else 11 if a <= 16 else 8) for a in range(12, 21)) == 28
    )
    print("shape counts verified")


def example():
    with Path(__file__).with_name("arms28.csv").open() as fp:
        p = [tuple(map(int, r)) for r in list(reader(fp))[1:]]
    a, b = p[:20], p[20:]
    assert len(p) == 28 and all(x[0] < y[0] for x, y in zip(p, p[1:]))
    assert max(heights(a)) == max(heights(b)) == 4 and max(heights(p)) == 5
    assert len(max_convex(p)) == 6
    signs = []
    for v in b:
        s = {turn(x, y, v) > 0 for x, y in combinations(a, 2)}
        assert len(s) == 1
        signs.append(s.pop())
    assert sum(signs) == 4
    print("example verified", len(a), len(b), sum(signs), len(b) - sum(signs))


if __name__ == "__main__":
    check()
    example()
