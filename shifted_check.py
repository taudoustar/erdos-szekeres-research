"""终点列号等于起点行号或比它小 1。仅用 Python 3.10+ 标准库。
复查平移后的两条接缝、向下闭合和环面计数。
"""

from argparse import ArgumentParser
from collections import Counter
from itertools import combinations_with_replacement
from random import Random

from adjacent_check import arrows, cell, verify_route


def find_path(m, up, down, holes):
    """Return a list of positions. Cells and positions are numbered from 1."""
    # Bit i means that the starting position can be i.
    init = [1 << i for i in range(m + 3)]
    init[0] = init[-1] = 0
    prev = init
    layers = []
    for r in range(1, m + 1):
        now = [0] * (m + 3)
        for j in range(1, m + 2):
            if cell(j, r) in holes:
                continue
            now[j] = prev[j]
            if (j - 1, r - 1) in up:
                now[j] |= prev[j - 1]
            if (j, r - 1) in down:
                now[j] |= prev[j + 1]
        layers.append(now)
        prev = now
    for j in range(1, m + 1):
        starts = prev[j] & (6 << j)
        if not starts:
            continue
        start = starts & -starts
        res = [j]
        for r in range(m - 1, 0, -1):
            if layers[r - 1][j] & start:
                pass
            elif (j - 1, r) in up and layers[r - 1][j - 1] & start:
                j -= 1
            else:
                assert (j, r) in down and layers[r - 1][j + 1] & start
                j += 1
            res.append(j)
        res.reverse()
        cells = [cell(j, r) for r, j in enumerate(res, 1)]
        assert len(set(cells)) == m and not set(cells) & holes
        assert cells[0][1] - cells[-1][0] in (0, 1)
        assert res[0] - res[-1] in (1, 2)
        return res
    return None


def neighbours(m, up, down, holes, v):
    j, r = v
    if j == m + 1:
        return
    if cell(j + 1, r) in holes:
        yield (j + 1, r), "R"
    if not j:
        return
    yield (j - 1, r), "L"
    if r < m:
        yield (j - 1, r + 1), "A"
        if (j, r) not in down:
            yield (j, r + 1), "u"
    elif j < m:
        yield (j + 1, 1), "u"
    if r > 1:
        yield (j - 1, r - 1), "B"
        if (j, r - 1) not in up:
            yield (j, r - 1), "v"
    elif j >= 2:
        yield (j - 2, m), "B"


def obstruction(m, up, down, holes):
    assert (1, 1) in holes
    M = m + 1
    q = [(0, r) for r in range(1, m + 1)]
    pred = {v: None for v in q}
    for z in q:
        if z[0] == M:
            route = []
            b = z[1]
            while pred[z]:
                z, t = pred[z]
                route.append(((z[0] - z[1]) % M, z[1], t))
            route.reverse()
            while b != z[1]:
                if b == 1:
                    route.extend([(m, 1, "R"), (0, 1, "v")])
                    b = m
                else:
                    route.append(((-b) % M, b, "v"))
                    b -= 1
            return route
        for v, t in neighbours(m, up, down, holes, z):
            if v not in pred:
                pred[v] = z, t
                q.append(v)
    return None


def check(m, pats, masks):
    labels = list(combinations_with_replacement(range(1, m + 1), 2))
    stats = Counter()
    seen = set()
    for pat in pats:
        up, down = arrows(m, pat)
        for mask in masks:
            holes = {z for j, z in enumerate(labels) if mask >> j & 1}
            closed = holes | {(1, 1)}
            path = find_path(m, up, down, closed)
            route = obstruction(m, up, down, closed)
            assert (path is None) == (route is not None)
            stats["instances"] += 1
            if path is not None:
                stats["difference_" + str(path[0] - path[-1])] += 1
                continue
            assert len(holes) >= m - 1
            stats["obstructions"] += 1
            if tuple(route) not in seen:
                seen.add(tuple(route))
                verify_route(m, route, closed, stats)
                stats["closed_via_corner"] += (0, 1, "v") in route
    stats["routes"] = len(seen)
    print(m, dict(stats))
    return stats


def main():
    if not __debug__:
        raise RuntimeError("请保留断言")
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--all-four", action="store_true")
    args = parser.parse_args()
    rng = Random(2718281)
    counts = Counter()
    for m in range(2, 11):
        p = (m - 1) ** 2
        n = m * (m + 1) // 2
        if m <= 3 or (m == 4 and args.all_four):
            pats, masks = range(1 << p), range(1 << n)
        else:
            pats = [rng.getrandbits(p) for _ in range(20)]
            masks = [rng.getrandbits(n) for _ in range(20)]
        counts += check(m, pats, masks)
    print("total", dict(counts))


if __name__ == "__main__":
    main()

