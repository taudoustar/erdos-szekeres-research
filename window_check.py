"""Check longest-cup cuts and the two sharp examples using Python 3.9+."""
from itertools import combinations, combinations_with_replacement
from math import comb

from cyclic_labels import lengths
from sign_sweeps import ranks, tables


def example(m, omit=False):
    scale = 200 * m**3
    for i in range(1, m + 1):
        if omit and i == 2:
            continue
        x, y = i * scale, i * i * scale
        yield x, y
        for j in range(1, m):
            y += j + (-16 * m**2 if j < i else 4 * m)
            yield x + j, y


def packing(intervals):
    """Maximum number of pairwise disjoint closed intervals."""
    s, end = 0, -1
    for a, b in sorted(intervals, key=lambda x: x[1]):
        if a > end:
            s += 1
            end = b
    return s


def examples():
    for m in range(3, 17):
        for omit in (False, True):
            points = list(example(m, omit))
            # Exact fractions, including a check that no three points are collinear.
            up, down, _ = lengths(points)
            assert max(map(max, up)) == m - 1 and max(map(max, down)) <= 3
            pairs = [(a, b) for a, b in combinations(range(len(points)), 2)
                     if up[a][b] == m - 1]
            assert packing(pairs) == m - int(omit)
            assert all((a, a + m - 1) in pairs for a in range(0, len(points), m))
            assert any(down[a][b] == 3 for a, b in pairs) == (not omit)
    print("Constructions checked for 3 <= m <= 16, both cases.")


def below(x, y):
    return all(a <= b for a, b in zip(x, y))


def check(n, z):
    m, d, t, color, _, _ = ranks(z, n)
    if d < 2 or m < 3:
        return 0, 0, 0
    h = [v[1:-1] for v in t]
    left = [min([v] + [u for u in range(v) if color[u, v] == 1]) for v in range(n)]
    right = [max([v] + [w for w in range(v + 1, n) if color[v, w] == d]) for v in range(n)]
    cuts = {x: max((left[u] for u in range(n) if below(h[u], x)), default=0)
            for x in combinations_with_replacement(range(1, m + 1), d - 2)}
    assert len(cuts) == comb(m + d - 3, d - 2)
    assert all(left[v] <= cuts[h[v]] <= right[v] for v in range(n))
    assert all(cuts[x] <= cuts[y] for x in cuts for y in cuts if below(x, y))

    # Test all longest cups, not just those with nondecreasing colors.
    spans = set()
    unmarked = count = 0
    for p in combinations(range(n), m):
        if not all(z[a, b, c] == 1 for a, b, c in zip(p, p[1:], p[2:])):
            continue
        count += 1
        unmarked += any(color[a, b] > color[b, c] for a, b, c in zip(p, p[1:], p[2:]))
        a, e = p[0], p[-1]
        spans.add((a, e))
        if color[a, e] < d:
            assert a <= cuts[h[a]] < e
        if color[a, e] > 1:
            assert a < cuts[h[e]] <= e
        for x in cuts:
            if below(h[a], x) and below(x, h[e]):
                assert a <= cuts[x] <= e
    assert count > 0
    best = [0] * (n + 1)
    for e in range(n):
        best[e + 1] = max([best[e]] + [best[a] + 1 + (1 < color[a, e] < d)
                                       for a in range(e) if (a, e) in spans])
    assert best[n] <= len(cuts)
    if d == 3 and not any((a, e) in spans and z[a, b, c] == z[b, c, e] == -1
                          for a, b, c, e in combinations(range(n), 4)):
        assert packing(spans) < m
    return 1, count, unmarked


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Checks require assertions enabled")
    examples()
    total = tested = cups = drops = 0
    for n in range(3, 8):
        for z in tables(n):
            total += 1
            i, j, k = check(n, z)
            tested += i
            cups += j
            drops += k
    print("Tables", total, "eligible", tested, "cups", cups, "with a drop", drops)

