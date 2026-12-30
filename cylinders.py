"""Finite checks for 少坐标限制与循环分界.md. Python 3.10+, stdlib only."""
from argparse import ArgumentParser
from itertools import combinations, product
from math import prod
from random import Random


def grid(side):
    return list(product(*(range(n) for n in side)))


def core(points, gaps):
    """Iterate deletion of all short fibers until stable."""
    cells = set(points)
    while True:
        old = len(cells)
        for i, h in enumerate(gaps):
            rows = {}
            for x in cells:
                rows.setdefault(x[:i] + x[i + 1:], []).append(x)
            cells = {x for row in rows.values() if len(row) > h for x in row}
        if len(cells) == old:
            return cells


def far_pair(points, gaps):
    return any(all(a + h <= b for a, b, h in zip(x, y, gaps))
               for x in points for y in points)


def sample(side, gaps, cylinders):
    """Greedily interpolate each newly covered part of the complement."""
    all_cells = set(grid(side))
    chosen = set()
    missing = set()
    max_num, max_den = 0, 1
    for fixed, values in cylinders:
        free = [i for i in range(len(side)) if i not in fixed]
        cylinder = {x for x in all_cells if tuple(x[i] for i in fixed) == values}
        new = cylinder - missing
        cells = new
        num, den = 1, 1
        for i in free:
            counts = [0] * side[i]
            for x in cells:
                counts[x[i]] += 1
            m = side[i] - gaps[i]
            use = set(sorted(range(side[i]), key=counts.__getitem__)[:m])
            cells = {x for x in cells if x[i] in use}
            num *= m
            den *= side[i]
        assert len(cells) * den <= len(new) * num
        if num * max_den > max_num * den:
            max_num, max_den = num, den
        chosen.update(cells)
        missing.update(cylinder)
    assert len(chosen) * max_den <= len(missing) * max_num
    return all_cells - missing, chosen, max_num, max_den


def check_cylinders(side, gaps, cylinders):
    kept, chosen, num, den = sample(side, gaps, cylinders)
    trimmed = core(kept, gaps)
    if far_pair(trimmed, gaps):
        return False, False
    dim = prod(n - h for n, h in zip(side, gaps))
    assert len(chosen) >= dim
    assert dim * den <= (prod(side) - len(kept)) * num
    return True, far_pair(kept, gaps)


def random_checks(trials):
    gen = Random(712660)
    ok = extra = 0
    for _ in range(trials):
        d = gen.randrange(2, 5)
        side = [gen.randrange(2, 6) for _ in range(d)]
        gaps = [gen.randrange(1, n) for n in side]
        cylinders = []
        for _ in range(gen.randrange(1, 3 * sum(side))):
            fixed = gen.sample(range(d), gen.randrange(1, d))
            cylinders.append((fixed, [gen.randrange(side[i]) for i in fixed]))
        passed, gain = check_cylinders(side, gaps,
                                       [(s, tuple(t)) for s, t in cylinders])
        ok += passed
        extra += gain
    print(f"rectangles {trials}, eligible {ok}, needing deletion {extra}")


def exhaustive_cylinders():
    """All pair constraints on {0,1}^3, including overlapping cylinders."""
    choices = list(product(combinations(range(3), 2), product(range(2), repeat=2)))
    count = extra = 0
    for mask in range(1 << len(choices)):
        cylinders = [c for i, c in enumerate(choices) if mask >> i & 1]
        passed, gain = check_cylinders([2] * 3, [1] * 3, cylinders)
        count += passed
        extra += gain
    print(f"binary cylinder families {1 << len(choices)}, eligible {count}, "
          f"needing deletion {extra}")


def table(n, f):
    return tuple(tuple(f(b, c) for c in range(n)) for b in range(n))


def rules(n, scores):
    for i, f in enumerate(scores):
        g = scores[(i + 1) % 3]
        for c in range(n):
            if any(f[b][c] < f[b + 1][c] for b in range(n - 1)):
                if any(g[c][a] < g[c][a + 1] for a in range(n - 1)):
                    return False
    f, g, k = scores
    for a, b, c in product(range(n - 1), repeat=3):
        if (f[b][c] < f[b + 1][c] and g[c][a] < g[c + 1][a]
                and k[a][b] < k[a + 1][b]):
            return False
    return True


def good(n, h, scores):
    f, g, k = scores
    return {(a, b, c) for a, b, c in product(range(n), repeat=3)
            if 0 <= b - f[b][c] < h and 0 <= c - g[c][a] < h
            and 0 <= a - k[a][b] < h}


def masks(n, table_values):
    """Compress the three cyclic roles of one score table into bit masks."""
    small = list(product(range(n - 1), repeat=3))
    cube = list(product(range(n), repeat=3))
    active = []
    transverse = []
    rise = [[] for _ in range(3)]
    hit = [[[] for _ in range(3)] for _ in range(n - 1)]
    for f in table_values:
        active.append(sum(1 << c for c in range(n)
                          if any(f[b][c] < f[b + 1][c] for b in range(n - 1))))
        transverse.append(sum(1 << b for b in range(n)
                              if any(f[b][c] < f[b][c + 1] for c in range(n - 1))))
        for pos in range(3):
            j, k = (pos + 1) % 3, (pos + 2) % 3
            rise[pos].append(sum(1 << i for i, x in enumerate(small)
                                 if f[x[j]][x[k]] < f[x[j] + 1][x[k]]))
            for t in range(n - 1):
                hit[t][pos].append(sum(1 << i for i, x in enumerate(cube)
                                       if 0 <= x[j] - f[x[j]][x[k]] <= t))
    allowed = [{i for i, y in enumerate(transverse) if not x & y} for x in active]
    return allowed, rise, hit


def exhaustive_scores(n, colors):
    vals = [tuple(row[i:i + n] for i in range(0, n * n, n))
            for row in product(range(colors), repeat=n * n)]
    allowed, rise, hit = masks(n, vals)
    previous = [{i for i, row in enumerate(allowed) if j in row}
                for j in range(len(vals))]
    count = 0
    maxima = [0] * (n - 1)
    for i, row in enumerate(allowed):
        for j in row:
            both = rise[0][i] & rise[1][j]
            init = [t[0][i] & t[1][j] for t in hit]
            for k in previous[i] & allowed[j]:
                if both & rise[2][k]:
                    continue
                count += 1
                for t, bitset in enumerate(init):
                    z = (bitset & hit[t][2][k]).bit_count()
                    if z > maxima[t]:
                        maxima[t] = z
                        witness = vals[i], vals[j], vals[k]
                        assert rules(n, witness)
                        assert len(good(n, t + 1, witness)) == z
    assert all(m <= n * h * (2 * n - h) for h, m in enumerate(maxima, 1))
    print(f"scores L={n}, alphabet={colors}, total={len(vals)**3}, "
          f"eligible={count}, maxima={maxima}")


def example(n, h, ordered):
    k = n - h
    f = table(n, lambda b, c: k if c < k else min(b, k))
    g = table(n, lambda c, a: k if ordered and c == k - 1 else min(c, k))
    z = table(n, lambda a, b: a)
    return f, g, z


def check_order(n, h, scores):
    """One total order, tested on every pair of unit increments."""
    k = n - h

    def key(x):
        a, b, c = x
        return (sum(x), 0, b, a, c) if c >= k else (sum(x), 1, a, c, b)

    def score(i, x):
        return scores[i][x[(i + 1) % 3]][x[(i + 2) % 3]]

    for x in product(range(n), repeat=3):
        y = [tuple(v + (r == j) for r, v in enumerate(x)) for j in range(3)]
        for i, j in combinations(range(3), 2):
            if x[i] + 1 == n or x[j] + 1 == n:
                continue
            if key(y[i]) > key(y[j]):
                i, j = j, i
            assert score(j, y[i]) <= score(j, y[j])


def check_examples(bound):
    count = 0
    for n in range(2, bound + 1):
        for h in range(1, n):
            s = example(n, h, False)
            assert rules(n, s)
            assert len(good(n, h, s)) == n * h * (2 * n - h)
            t = example(n, h, True)
            assert rules(n, t)
            check_order(n, h, t)
            assert len(good(n, h, t)) == n * h * (2 * n - h - 1)
            count += 1
    print(f"sharp and ordered examples {count} pairs (L,h)")


if __name__ == "__main__":
    parser = ArgumentParser()
    parser.add_argument("--test", action="store_true")
    parser.add_argument("--limit", type=int, default=14)
    args = parser.parse_args()
    check_examples(args.limit)
    if args.test:
        exhaustive_cylinders()
        random_checks(2000)
        exhaustive_scores(2, 3)
        exhaustive_scores(3, 2)
