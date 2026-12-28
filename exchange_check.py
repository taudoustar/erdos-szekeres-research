"""Verify equal-color exchanges and sorting. Standard library only."""
from collections import Counter
from itertools import combinations

from sign_sweeps import ranks, tables
from splice_check import word, ordered


def shorter(u, v):
    return all(i <= j for i, j in zip(u, v))


def swap(x, y, words, c):
    """Return the two new chains, preserving the common step color."""
    for r, (i, j) in enumerate(zip(words[x], words[y]), 1):
        if (i == j == c.get((x[r-1], y[r])) == c.get((y[r-1], x[r]))):
            a, b = x[:r] + y[r:], y[:r] + x[r:]
            assert a in words and b in words
            return a, b
    raise AssertionError((x, y, words[x], words[y]))


def frames(paths, words):
    return Counter((r, p, before, after)
                   for x in paths
                   for r, (p, before, after) in enumerate(
                       zip(x, (0,) + words[x], words[x] + (0,))))


def test(n, m, c, stats):
    words = {}
    for x in combinations(range(n), m):
        w = word(x, c)
        if ordered(w):
            words[x] = w
    for x, y in combinations(words, 2):
        if x[0] < y[0] and x[-1] <= y[-1] and shorter(words[x], words[y]):
            a, b = swap(x, y, words, c)
            assert frames([a, b], words) == frames([x, y], words)
            stats['pairs'] += 1
            stats['strict'] += x[-1] < y[-1]
            stats['disjoint_vertices'] += not (set(x) & set(y))
    paths = list(words)
    changed = False
    while True:
        for i, j in combinations(range(len(paths)), 2):
            x, y = paths[i], paths[j]
            if x[0] < y[0] and x[-1] < y[-1] and shorter(words[x], words[y]):
                a, b = swap(x, y, words, c)
                assert a[0]*a[-1] + b[0]*b[-1] < x[0]*x[-1] + y[0]*y[-1]
                paths[i], paths[j] = a, b
                stats['moves'] += 1
                changed = True
                break
        else:
            break
    if changed:
        assert frames(paths, words) == frames(words, words)
        for x, y in combinations(paths, 2):
            assert (x[0] == y[0] or x[-1] >= y[-1] or not shorter(words[x], words[y]))
        stats['sorted'] += 1


def example():
    height = (3, 4, 11, 0, 31, 0, 3)
    area = {(i, j, k): (j-i)*(height[k]-height[i]) - (k-i)*(height[j]-height[i])
            for i, j, k in combinations(range(7), 3)}
    assert min(map(abs, area.values())) == 6
    z = {t: (1 if a > 0 else -1) for t, a in area.items()}
    m, d, _, c, _, _ = ranks(z, 7)
    assert (m, d) == (4, 2)
    assert word((0, 1, 2, 4), c) == (2, 2, 2)
    assert word((1, 3, 5, 6), c) == (1, 2, 2)
    assert z[1, 2, 3] == -1
    assert word((0, 3, 5, 6), c) == (2, 2, 2)
    print('Seven-point example checked.')


if __name__ == '__main__':
    example()
    stats = Counter()
    for n in range(2, 8):
        for z in tables(n):
            m, d, _, c, u, _ = ranks(z, n)
            test(n, m, c, stats)
            test(n, d+1, {e: m-v for e, v in u.items()}, stats)
            stats['tables'] += 1
    print(dict(stats))
