"""原外积向量、每点一个参数的特化与任意线性投影。仅用 Python 3.10+ 标准库。

python -B vertex_exterior.py --test
python -B vertex_exterior.py --load points32.csv
"""
from argparse import ArgumentParser
from itertools import combinations
from pathlib import Path
from random import Random

from cup_exterior import PRIME, events, example_set, read_file, slots, rank, multiply
from layered_exterior import direct, subrank, delta
from convex_check import max_convex


def vertex(n, edges, m, seed, independent=False):
    """编号从 0 开始。入边 i->j 的第 k 坐标用参数 t[j] 的 mi+k+1 次幂。"""
    rng = Random(seed)
    t = [rng.randrange(1, PRIME) for _ in range(n)]
    masks, steps = slots(m, m)
    rows = [[1]+[0]*(len(masks)-1) for _ in range(n)]
    data = {}
    for i, j in edges:
        x = ([rng.randrange(1, PRIME) for _ in range(m)] if independent else
             [pow(t[j], m*i+k+1, PRIME) for k in range(m)])
        inc = multiply(rows[i], x, steps)
        rows[j] = [(a+b) % PRIME for a, b in zip(rows[j], inc)]
        data[i, j] = ([1]*(m+1), x)
    return rows, data


def project(rows, images):
    """images[i] 是第 i 个外积基元素在目标空间中的像。"""
    return [[sum(v*w for v, w in zip(row, col)) % PRIME
             for col in zip(*images)] for row in rows]


def audit(n, edges, m, seed):
    rng = Random(seed+1000000)
    # 保留各种次数组合，另作两个不按次数分离的线性映射。
    Ds = range(1 << (m+1))
    maps = []
    for d in (min(n-1, 5), n+1):
        f = [[rng.randrange(-1, 2) for _ in range(d)] for _ in range(1 << m)]
        f[0] = [0]*d
        if d > 3:
            for i in range(1 << m):
                if i.bit_count() <= 1:
                    f[i][1:] = [0]*(d-1)
        maps.append(f)
    widths = [[rank([r for i, r in enumerate(f) if i.bit_count() <= h])
               for h in range(m+1)] for f in maps]
    losses = [[0]*(len(Ds)+len(maps)) for _ in range(2)]
    avoid = [0]*(m+1)
    target = [0]*len(maps)
    cnt = 0
    for mask in range(1, 1 << n):
        idx = {v: (mask % (1 << v)).bit_count() for v in range(n) if mask >> v & 1}
        k = len(idx)
        sub = [(idx[i], idx[j]) for i, j in edges if i in idx and j in idx]
        for mode in (0, 1):
            rows, data = vertex(k, sub, m, seed+mask, independent=bool(mode))
            ref, longest = direct(k, sub, m, data)
            assert rows == ref
            for h in range(longest+1, m+1):
                avoid[h] = max(avoid[h], k)
            for D in Ds:
                losses[mode][D] = max(losses[mode][D], k-subrank(rows, m, D))
                cnt += 1
            for j, f in enumerate(maps):
                s = len(Ds)+j
                losses[mode][s] = max(losses[mode][s], k-rank(project(rows, f)))
                target[j] = max(target[j], k-widths[j][min(m, longest)])
                cnt += 1
    want = [delta(n, m, D, avoid) for D in Ds]+target
    for mode in (0, 1):
        assert losses[mode] == want, (m, n, seed, mode, losses[mode], want)
    return cnt, 2*len(want)


def test():
    rng = Random(620031)
    tables = rows = checks = identities = 0
    for n in range(2, 9):
        for m in (2, 3, 4, 5):
            p = [(i, rng.randrange(10**7)) for i in range(n)]
            assert all((b[1]-a[1])*(c[0]-a[0]) != (c[1]-a[1])*(b[0]-a[0])
                       for a, b, c in combinations(p, 3))
            edges = events(p)
            for order in (edges, edges[::-1]):
                a, b = audit(n, order, m, 12345+tables*1000)
                tables += 1
                rows += (1 << n)-1
                checks += a
                identities += b
    print(f'{tables} tables, {rows} nonempty subsets, {checks} ranks, '
          f'{identities} maximum deficiency identities.')
    examples = 0
    for name, p in example_set():
        m = len(max_convex(p))-1
        n = len(p)
        for order in (events(p), events(p)[::-1]):
            vs, _ = vertex(n, order, m, 1123)
            assert rank(vs) == n, name
            examples += 1
    print(f'Full row rank for {examples} directions with one scalar per point.')


def main():
    ap = ArgumentParser(description=__doc__)
    ap.add_argument('--test', action='store_true')
    ap.add_argument('--load', type=Path)
    args = ap.parse_args()
    if args.test:
        test()
    if args.load:
        p = read_file(args.load)
        m = len(max_convex(p))-1
        if not 1 <= m <= 12:
            raise ValueError('仅用于 1 <= m <= 12 的小型例子')
        for rev in (False, True):
            order = events(p)
            rows, _ = vertex(len(p), order[::-1] if rev else order, m, 1123)
            single = [subrank(rows, m, 1 << h) for h in range(m+1)]
            cumul = [subrank(rows, m, (2 << h)-1) for h in range(m+1)]
            print(f'N={len(p)}, m={m}, reflected={rev}, grades={single}, ranks={cumul}')
    if not args.test and not args.load:
        ap.print_help()


if __name__ == '__main__':
    main()
