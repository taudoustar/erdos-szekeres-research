"""在外侧竖线旁加入多组有内部结构的点簇。支持优化、导出坐标与独立凸集检查。"""

from fractions import Fraction
from math import comb
from itertools import combinations
from csv import reader, writer
from argparse import ArgumentParser
from realrows import Strip, integers
from convex_check import turn, max_convex, lower_example


def mass(K, a):
    """簇内最长帽为 a 个点，杯至多 K 个点。"""
    return sum(comb(K - 1, i) for i in range(a))


def plant(K, a):
    """标准分层构造的前 a 层翻号，取得上述权重。"""
    h = mass(K, a)
    return [(x, -y) for x, y in lower_example(K + 1)[:h]]


def compositions(q):
    if q == 0:
        yield ()
    for a in range(1, q + 1):
        for rest in compositions(q - a):
            yield (a,) + rest


def search(H):
    """H 为 Strip。求总权重最大的可实现的这种有序簇列。"""
    if H.p != H.K - 1 or H.q != H.K - 1:
        raise ValueError("不适用")
    K = H.K
    G, U, D = H.intervals()

    def choice(a):
        cells = []
        start = 0
        for r in range(len(a)):

            def legal(v):
                total = a[r]
                if max(i + j for i, j in zip(U[v], D[v])) + total > K + 1:
                    return False
                for l in range(r - 1, -1, -1):
                    total += a[l]
                    if max(i + j for i, j in zip(U[cells[l]], D[v])) + total > K + 1:
                        return False
                return True

            while start < len(G) and not legal(G[start]):
                start += 1
            if start == len(G):
                return None
            cells.append(G[start])
        return cells

    best = (0, [], ())
    t = H.shortest("cap")[0]
    m = [mass(K, a) for a in range(t + 1)]
    for z in range(t, 0, -1):
        for a in compositions(z):
            w = sum(m[v] for v in a)
            if w <= best[0]:
                continue
            sol = choice(a)
            if sol is not None:
                best = w, sol, a
    return best


def realize(H, cells, cap):
    if not cells:
        return H.Q
    K = H.K
    W = [plant(K, v) for v in cap]
    Y = [v for i in sorted(set(cells)) for v in H.sample(i, cells.count(i))]
    Z = [y - Y[0] + 1 for y in Y]
    bound = min(
        [Fraction(1)]
        + [(a - b) / 8 for a, b in zip(Z[1:], Z)]
        + [(h - y) / 2 for h in H.H for y in Y if h > y]
    )
    assert bound > 0
    # 先用 (g,y) 坐标，以 g=z^2 的切线为簇的方向。
    A = []
    block = []
    for r, (C, y, z) in enumerate(zip(W, Y, Z)):
        x0 = C[0][0]
        h0 = C[0][1]
        scale = bound / (C[-1][0] - x0 + 1)
        width = max(abs(v - h0) for u, v in C)
        eta = scale * bound / (4 * width + 2)
        for u, v in C:
            h = scale * (u - x0)
            A.append((z * z + 2 * z * h - eta * (v - h0), y + h))
            block.append(r)
    assert all(a[0] < b[0] and a[1] < b[1] for a, b in zip(A, A[1:]))
    assert all(
        turn(A[i], A[j], A[k]) < 0
        for i, j, k in combinations(range(len(A)), 3)
        if block[i] != block[k]
    )
    for h, (x, y) in enumerate(A):
        assert sum(z < y for z in H.H) == cells[block[h]] and y not in H.H
    # 水平压缩，令各符号与极限值相符。
    scale = Fraction(H.Q[0][0] - H.c, 2 * A[-1][0])
    while True:
        P = [(H.c + g * scale, y) for g, y in A]
        if all(turn(p, q, b) < 0 for p, q in combinations(P, 2) for b in H.Q) and all(
            turn(p, H.Q[i], H.Q[j]) * (p[1] - v) > 0
            for p in P
            for (i, j), v in H.heights.items()
        ):
            break
        scale /= 2
    P = integers(P + H.Q)
    assert len(max_convex(P)) <= K
    return P


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--K", type=int, default=6)
    parser.add_argument("--c", type=Fraction, default=Fraction(-1))
    parser.add_argument("--load")
    parser.add_argument("--save")
    opt = parser.parse_args()
    if opt.load:
        with open(opt.load, encoding="utf-8-sig") as f:
            B = [tuple(map(Fraction, (x, y))) for x, y in reader(f) if x.strip() != "x"]
    else:
        k = opt.K
        B = lower_example(k + 1)[mass(k, min(k - 1, 3)) :]
    T = Strip(B, opt.c, opt.K)
    k, cells, a = search(T)
    print("最多加入", k, "个点。各簇的单元和帽点数", list(zip(cells, a)))
    P = integers(realize(T, cells, a))
    assert len(P) == k + len(B)
    print("总点数", len(P), "最大凸集", len(max_convex(P)))
    if opt.save:
        with open(opt.save, "w", newline="", encoding="utf-8") as f:
            w = writer(f)
            w.writerow(["x", "y"])
            w.writerows(P)


if __name__ == "__main__":
    main()
