"""用整数行列式和凸包检查《终点森林》的 14 点例子。Python 3.9+，无需第三方库。"""

from itertools import combinations, combinations_with_replacement
from math import comb
from convex_check import hull, max_convex
from prefix_check import ranks

POINTS = [
    (0, 2512),
    (357, 158),
    (377, 18),
    (378, 0),
    (866, 1425),
    (867, 1544),
    (1043, 1200),
    (1102, 1080),
    (1189, 1187),
    (1190, 1214),
    (1212, 1218),
    (1213, 914),
    (1324, 1030),
    (2512, 0),
]


def graph(points, m):
    u, c, labels = ranks(points, 3)
    assert max(map(max, c)) <= 3 and max(map(max, u)) <= m - 1
    assert len(set(labels)) == len(points)
    unused = set(combinations_with_replacement(range(1, m), 3)) - set(labels)
    edges = [(a, b + 1) for a, b, k in labels if k == m]
    assert len(points) == comb(m + 1, 3) - len(unused) + len(edges)
    component = list(range(m + 2))
    removed = 0
    for i, j in edges:
        if component[i] == component[j]:
            removed += 1
        else:
            component = [component[i] if v == component[j] else v for v in component]
    return labels, unused, edges, removed


if __name__ == "__main__":
    labels, holes, edges, needed = graph(POINTS, 4)
    assert len(max_convex(POINTS)) == 5
    assert holes == {(2, 3, 3)}
    assert set(edges) == {(1, 2), (1, 4), (1, 5), (2, 5), (4, 5)}
    assert needed == 2
    count = sum(len(hull(sub)) < 6 for sub in combinations(POINTS, 6))
    assert count == comb(14, 6) == 3003
    print("全部标号", labels)
    print("缺失标号", holes, "终点图的边", edges)
    print("至少删边", needed, "检查的六元组", count)
