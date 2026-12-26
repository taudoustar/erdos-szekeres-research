"""Erdős–Szekeres 下界的整数坐标与独立验证。Python 3.9+，无需第三方库。

示例
  python convex_check.py 7 --brute --save points.csv
  python convex_check.py --load points.csv
  python convex_check.py 3 4 5 6 7 8 9 10

--load 接受每行两个整数 x,y，允许以 x,y 为标题。要求无三点共线。
数字参数 n 指希望强迫出现的边数，构造有 2**(n-2) 个点。
--brute 另用凸包法逐个检查所有 n 元子集，只建议 n <= 7。
"""
from argparse import ArgumentParser
from csv import reader, writer
from fractions import Fraction
from itertools import combinations, groupby
from math import comb
from pathlib import Path


def lower_example(n):
    """构造 n-1 层。层号 i 等于二进制字中 0 的个数。"""
    if n < 3:
        raise ValueError("n 至少为 3")
    k = n - 2
    r = 4 ** k
    d = 4 * (k + 1) * r
    layers = [[] for _ in range(k + 1)]
    for word in range(1 << k):
        digits = [j for j in range(k) if (word >> j) & 1]
        i = k - len(digits)
        x = i * d + sum(4 ** j for j in digits)
        y = i * i * r * d + sum(16 ** j for j in digits)
        layers[i].append((x, y))
    assert [len(layer) for layer in layers] == [comb(k, i) for i in range(k+1)]
    return [p for layer in layers for p in layer]


def turn(a, b, c):
    return (b[0]-a[0])*(c[1]-a[1]) - (b[1]-a[1])*(c[0]-a[0])


def hull(points):
    """Andrew 单调链凸包。只保留极点。"""
    def boundary(seq):
        stack = []
        for p in seq:
            while len(stack) >= 2 and turn(stack[-2], stack[-1], p) <= 0:
                stack.pop()
            stack.append(p)
        return stack
    p = sorted(set(points))
    if len(p) <= 1:
        return p
    return boundary(p)[:-1] + boundary(reversed(p))[:-1]


def max_convex(points):
    """按有理斜率扫描所有边。返回一个最大凸子集的原始点编号（从 1 起）。

    up[a][j] 是当前可用斜率下，从 a 到 j 的最长严格递增链的边数。
    down[b][i] 是当前可用斜率下，从 i 到 b 的最长严格递减链的边数。
    沿反方向扩展第二种链，因此两张表可以同时从小斜率向大斜率更新。
    时间 O(N^3)，空间 O(N^2)，均按算术操作计。
    """
    size = len(points)
    if size != len(set(points)):
        raise ValueError("有重复点")
    if size <= 2:
        return list(range(1, size+1))
    # 仿射剪切保留凸性，并保证所有整数点的第一坐标不同。
    scale = max(y for x,y in points) - min(y for x,y in points) + 1
    ordered = sorted((scale*x + y, y, i) for i,(x,y) in enumerate(points, 1))
    edges = sorted((Fraction(ordered[j][1]-ordered[i][1],
                             ordered[j][0]-ordered[i][0]), i, j)
                   for i,j in combinations(range(size), 2))
    up, down = ([[-1]*size for _ in points] for _ in range(2))
    for i in range(size):
        up[i][i] = down[i][i] = 0
    for _, group in groupby(edges, key=lambda e:e[0]):
        used = set()
        for _, i, j in group:
            if i in used or j in used:
                raise ValueError("检测到三点共线")
            used.update((i, j))
            # 同斜率且无共同端点的边，无法互相续接。
            for a in range(i+1):
                if up[a][i] >= 0 and up[a][i]+1 > up[a][j]:
                    up[a][j] = up[a][i]+1
            for b in range(j, size):
                if down[b][j] >= 0 and down[b][j]+1 > down[b][i]:
                    down[b][i] = down[b][j]+1
    length, a, b = max((up[a][b]+down[b][a], a, b)
                       for a,b in combinations(range(size), 2))
    # 回溯时重新施加相应的斜率上限。最终表中的前驱可能已被更长的链覆盖。
    def chain(sign):
        paths = {a:(a,)}
        for _, i, j in (edges if sign == 1 else reversed(edges)):
            if a <= i < j <= b and i in paths and len(paths[i])+1 > len(paths.get(j, ())):
                paths[j] = paths[i] + (j,)
        return paths[b]
    vertices = chain(1) + chain(-1)[-2:0:-1]
    result = [ordered[i][2] for i in vertices]
    assert len(result) == length == len(hull([points[i-1] for i in result]))
    return result


def brute_check(points, n):
    count = 0
    for subset in combinations(points, n):
        count += 1
        if len(hull(subset)) == n:
            raise AssertionError(f"找到凸 {n} 边形 {subset}")
    assert count == comb(len(points), n)
    print(f"  Exhaustive hull check: {count:,} subsets of size {n}, none convex.")


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("n", type=int, nargs="*")
    parser.add_argument("--brute", action="store_true")
    parser.add_argument("--save", type=Path)
    parser.add_argument("--load", type=Path)
    args = parser.parse_args()
    if args.load:
        if args.n or args.save or args.brute:
            parser.error("--load 须单独使用")
        with args.load.open(encoding="utf-8-sig", newline="") as fp:
            rows = [row for row in reader(fp) if row]
        if rows and [s.strip().lower() for s in rows[0]] == ["x","y"]:
            rows.pop(0)
        data = [(int(x), int(y)) for x,y in rows]
        result = max_convex(data)
        print(f"N={len(data)}  maximum={len(result)}  vertices={result}")
        return
    if args.save and len(args.n) > 1:
        parser.error("--save 一次只保存一组点")
    for n in args.n or [7]:
        data = lower_example(n)
        result = max_convex(data)
        print(f"n={n}  N={len(data)}  maximum={len(result)}  vertices={result}", flush=True)
        assert len(result) == n-1
        if args.brute:
            brute_check(data, n)
        if args.save:
            with args.save.open("w", encoding="utf-8", newline="") as fp:
                out = writer(fp)
                out.writerow(("x","y"))
                out.writerows(data)


if __name__ == "__main__":
    main()
