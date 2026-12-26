"""构造并检测《临界凸子集》的等号例子。只需要同目录 convex_check.py。"""

from math import cos, sin, pi
from itertools import combinations
from convex_check import max_convex, hull, turn


def example(t):
    k = 2 * t - 1
    B = [
        (round(10**8 * cos(2 * pi * i / k)), round(10**8 * sin(2 * pi * i / k)))
        for i in range(k)
    ]
    P = []
    for i, b in enumerate(B):
        c = B[(i + 1) % k]
        P.append(tuple(200000 * x for x in b))
        P.append(tuple(99999 * (x + y) for x, y in zip(b, c)))
    # 只有产生初始整数近似用了浮点。下列计算全部是整数或精确分数。
    return P


def verify(t, deep=False):
    P = example(t)
    n = len(P)
    triples = {tuple(sorted((i, i + 1, (i + 2) % n))) for i in range(0, n, 2)}
    for a in combinations(range(n), 3):
        q = turn(*(P[i] for i in a))
        assert q < 0 if a in triples else q > 0
    L = 3 * t - 2
    assert len(max_convex(P)) == L
    for v in range(n):
        if v % 2 == 0:
            keep = set(range(1, n, 2)) | {(v + 2 + 4 * j) % n for j in range(t - 1)}
        else:
            keep = (set(range(1, n, 2)) - {v}) | {(v + 1 + 4 * j) % n for j in range(t)}
        assert v not in keep and len(keep) == L and len(hull([P[i] for i in keep])) == L
    # 沿双圈每次从一个奇数点前进一个位置，再一次，再两次。
    # 轨迹只取相邻点对及从奇数点到下一奇数点的弦。
    walk = [(4 * j + b + 1) % n for j in range(n // 2) for b in range(3)]
    assert len(walk) == 2 * L + 1
    E = list(zip(walk, walk[1:] + walk[:1]))
    assert len(E) == len(set(E))
    assert sum((j - i) % n for i, j in E) == 2 * n
    for (i, j), (_, k) in zip(E, E[1:] + E[:1]):
        assert turn((0, 0), P[i], P[j]) > 0 and turn(P[i], P[j], P[k]) > 0
    if deep:
        assert all(len(hull(q)) < L + 1 for q in combinations(P, L + 1))
    print(t, n, L, len(walk), "ok")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("请勿关闭断言")
    print("t  点数  最大凸子集  双圈长度")
    for t in range(2, 21):
        verify(t, t <= 5)
