"""核验在无凸六边形点集中指定两点的障碍。只用整数凸包。
运行 python -B retain_examples.py。需同目录的 convex_check.py。
"""
from itertools import combinations

from convex_check import hull, turn


HULL_PAIR = [
    (-102, -89), (-246, 149), (14, 130), (9, 78), (7, 74), (9, -7),
    (1, -14), (16, -24), (267, 112), (11, -28), (-12, -58),
    (6, -74), (20, -249),
]

MIXED_PAIR = [
    (-483, -448), (-38, 507), (-56, 468), (-242, 54), (-82, -16),
    (-68, -2), (-31, -40), (-10, -22), (17, -26), (29, -106),
    (98, -61), (264, -103), (601, -206),
]

INNER_PAIR = [
    (-43, -179), (-116, 134), (-79, -24), (-57, 48), (-39, -2),
    (-20, 7), (-22, -13), (-19, -8), (27, 35), (-11, -82),
    (32, 46), (41, 57), (34, -50), (129, 15), (143, 16),
]


def check(points, blocked, how_many_hull, counts):
    n=len(points)
    ids=range(n)
    h=(n+1)//2
    assert all(turn(*t) for t in combinations(points,3))
    vertices={points.index(p) for p in hull(points)}
    assert len(vertices.intersection(blocked))==how_many_hull

    def convex(t):
        return len(hull(points[i] for i in t))==len(t)

    assert not any(convex(t) for t in combinations(ids,6))
    pentagons={t for t in combinations(ids,5) if convex(t)}
    valid=[set(x) for x in combinations(ids,h)
           if all(t not in pentagons for t in combinations(x,5))]
    assert all(any(i in s for s in valid) for i in ids)
    failed=[p for p in combinations(ids,2) if all(not s.issuperset(p) for s in valid)]
    assert failed==[blocked]
    assert (len(pentagons),len(valid))==counts
    print(f'N={n}，凸包顶点={sorted(vertices)}，凸五边形={len(pentagons)}，'
          f'合格的 {h} 点集={len(valid)}，不能同时指定的点对={failed}')


if __name__=='__main__':
    check(HULL_PAIR, (0,1), 2, (109,553))
    check(MIXED_PAIR, (1,2), 1, (112,624))
    check(INNER_PAIR, (2,3), 0, (234,340))

