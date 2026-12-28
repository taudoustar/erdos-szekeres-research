"""Run with Python 3 and sign_sweeps.py, signotope_base.py in this folder."""
from collections import Counter
from itertools import combinations, product
from math import comb

from sign_sweeps import tables, ranks


POINTS = [
    (0, 137), (15, 108), (42, 79), (52, 31), (53, 20), (72, 43),
    (105, 0), (106, 61), (116, 58), (125, 105), (127, 104), (147, 141),
]


def area(i, j, k):
    x, y = POINTS[i]
    a, b = POINTS[j]
    c, d = POINTS[k]
    return (a - x) * (d - y) - (b - y) * (c - x)


def intervals(paths):
    all_pairs = {(p[0], p[-1]) for p in paths}
    return sorted(
        (a, b) for a, b in all_pairs
        if not any(i <= a and b <= j and (a, b) != (i, j) for i, j in all_pairs)
    )


def word(path, colors):
    return tuple(colors[u, v] for u, v in zip(path, path[1:]))


def ordered(w):
    return all(i <= j for i, j in zip(w, w[1:]))


def check(n, m, d, colors, stats):
    paths = {}
    switches = {}
    for x in combinations(range(n), m):
        w = word(x, colors)
        if ordered(w):
            paths[x] = w
            switches[x] = tuple(sum(c <= i for c in w) for i in range(1, d))

    mx = intervals(paths)
    assert len(mx) <= comb((m - 1) // 2 + d - 1, d - 1)
    if m == 4:
        for (a, b), (c, e) in combinations(mx, 2):
            early = [w[1] for x, w in paths.items() if (x[0], x[-1]) == (a, b)]
            late = [w[1] for x, w in paths.items() if (x[0], x[-1]) == (c, e)]
            assert min(early) > max(late)
    stats["sweeps"] += 1
    for x, y in product(paths, repeat=2):
        if x[0] > y[0] or x[-1] > y[-1]:
            continue
        u, v = paths[x], paths[y]
        fit = all(a <= b for a, b in zip(u, v[1:]))
        assert fit == all(b <= a + 1 for a, b in zip(switches[x], switches[y]))
        if not fit:
            continue
        stats["fit"] += 1
        if x != y and set(x) & set(y):
            stats["shared"] += 1
        if x[-1] < y[0]:
            stats["disjoint_intervals"] += 1
        assert any(x[i] < y[i + 1] and x[:i + 1] + y[i + 1:] in paths
                   for i in range(m - 1))
    return paths


def sample():
    n = len(POINTS)
    assert all(p[0] < q[0] for p, q in zip(POINTS, POINTS[1:]))
    det = {t: area(*t) for t in combinations(range(n), 3)}
    assert min(abs(v) for v in det.values()) == 5
    z = {t: (1 if v > 0 else -1) for t, v in det.items()}

    def chains(k, sign):
        return [q for q in combinations(range(n), k)
                if all(z[s] == sign for s in combinations(q, 3))]

    cups = chains(5, 1)
    caps = chains(4, -1)
    assert cups and not chains(6, 1) and caps and not chains(5, -1)
    assert not ({(x[0], x[-1]) for x in cups} & {(y[0], y[-1]) for y in caps})
    actual = intervals(caps)
    assert actual == [(0, 4), (1, 6), (3, 8), (4, 10), (6, 11)]
    m, d, _, C, U, _ = ranks(z, n)
    assert (m, d) == (5, 3)
    stats = Counter()
    check(n, m, d, C, stats)
    marked = check(n, d + 1, m - 1, {e: m - u for e, u in U.items()}, stats)
    assert set(marked) <= set(caps)
    assert intervals(marked) == [(0, 4), (1, 6)]
    print("All maximal cap intervals", actual)
    print("Maximal intervals for the chosen sweep", intervals(marked))
    for a, b in actual:
        p = next(x for x in caps if x[0] == a and x[-1] == b)
        print(p, "U", word(p, U))


def exhaustive(limit=7):
    stats = Counter()
    for n in range(2, limit + 1):
        for z in tables(n):
            m, d, _, C, U, _ = ranks(z, n)
            stats["tables"] += 1
            check(n, m, d, C, stats)
            check(n, d + 1, m - 1, {e: m - u for e, u in U.items()}, stats)
    print(dict(stats))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    sample()
    exhaustive()

