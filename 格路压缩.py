"""复核《凸多边形问题》第 12 节的删位公式。
按指定的若干位分组，逐组检查压缩后的起终点不等式。
同目录运行 python 格路压缩.py 。只使用 Python 标准库。
"""
from collections import defaultdict
from itertools import combinations
from math import comb
from convex_check import lower_example, max_convex
from cyclic_labels import lengths, solve, encode


def shrink(a, b, k, mask, word):
    # R(0)=0，V(0)=c。先按 k 步分段再计数，出发层可为负。
    c = sum(word[t] == "1" for t in mask)
    d = len(mask)
    cycles, rem = divmod(a+b, 2*k)
    r = cycles*d
    v = cycles*d + c
    for step in range(rem):
        period, t = divmod(step, k)
        if t in mask:
            if int(word[t]) ^ period:
                r += 1
            else:
                v += 1
    return a-r, b-v


def check(points, k):
    points = sorted(points)
    U, D, events = lengths(points)
    a, b, loop = solve(U, D, k)
    if loop is not None:
        raise ValueError("此例不满足原始标号条件")
    words = encode(a, b, k, events)
    assert len(points) == 2**(k-1)
    for r in range(k-1):
        count = 0
        for mask in combinations(range(k), r):
            groups = defaultdict(list)
            for i, word in enumerate(words):
                groups[tuple(word[t] for t in mask)].append(i)
            assert len(groups) == 2**r
            for group in groups.values():
                count += 1
                assert len(group) == 2**(k-r-1)
                Q = [points[i] for i in group]
                u, d, _ = lengths(Q)
                # 同时平移 -k，使起始层减少 2k，码字不变，另测负数层。
                for shift in (0, -k):
                    starts = [shrink(a[i]+shift, b[i]+shift, k, mask, words[i])
                              for i in group]
                    for h, (x, _) in enumerate(starts):
                        for j in range(h, len(group)):
                            assert u[h][j] <= starts[j][1]-x <= k-r-d[h][j]
                assert len(max_convex(Q)) <= k-r
        assert count == comb(k, r)*2**r
        print(f"k={k}, fixed bits={r}, checked groups={count}, maximum allowed={k-r}")


if __name__ == "__main__":
    check(list(enumerate([30,0,5,18,13,27,33,9])), 4)
    check(lower_example(7), 6)
