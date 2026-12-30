"""下凸链的外积编码。Python 3.10+，只用标准库。

python -B cup_exterior.py --test
python -B cup_exterior.py --load points32.csv
"""
from argparse import ArgumentParser
from csv import reader
from fractions import Fraction
from functools import lru_cache
from itertools import combinations
from math import comb
from pathlib import Path
from random import Random

from convex_check import lower_example, max_convex
from endpoint_check import POINTS


PRIME = 1_000_003
ROOT = Path(__file__).resolve().parent


def events(points):
    """用可逆剪切打破横坐标的平局，按有理斜率列出全部边。"""
    scale = max(y for _, y in points) - min(y for _, y in points) + 1
    p = sorted((scale*x+y, y) for x, y in points)
    edges = sorted((Fraction(p[j][1]-p[i][1], p[j][0]-p[i][0]), i, j)
                   for i, j in combinations(range(len(p)), 2))
    return [(i, j) for _, i, j in edges]


@lru_cache(None)
def slots(m, d):
    """基按子集掩码编号，右边再外乘一个基向量。"""
    masks = [s for s in range(1 << m) if s.bit_count() <= d]
    pos = {s: j for j, s in enumerate(masks)}
    steps = [[(j, pos[s | (1 << a)], (-1)**((s >> a).bit_count()))
              for j, s in enumerate(masks) if not s >> a & 1 and s.bit_count() < d]
             for a in range(m)]
    return masks, steps


def multiply(row, vector, steps):
    res = [0]*len(row)
    for value, moves in zip(vector, steps):
        for r, s, sign in moves:
            res[s] += sign * row[r] * value
    return [a % PRIME for a in res]


def sweep(n, edges, m, d, values):
    masks, steps = slots(m, d)
    rows = [[1]+[0]*(len(masks)-1) for _ in range(n)]
    last = {i: j for i, j in edges}
    generators = [rows[0].copy()]
    for i, j in edges:
        alpha, x = values[i, j]
        prefix = rows[i].copy()
        if j == last[i]:
            assert not any(a == j for a, _ in edges[edges.index((i, j))+1:])
            for k in range(m):
                generators.append(multiply(prefix, [int(k == h) for h in range(m)], steps))
        prefix[0] = alpha
        delta = multiply(prefix, x, steps)
        rows[j] = [(a+b) % PRIME for a, b in zip(rows[j], delta)]
    return rows, generators


def direct(n, edges, m, d, values):
    """不使用扫描递推，枚举点子集和外积中所有非零基向量选择。"""
    masks, _ = slots(m, d)
    pos = {v: j for j, v in enumerate(masks)}
    result = [[1]+[0]*(len(masks)-1) for _ in range(n)]
    time = {e: h for h, e in enumerate(edges)}
    for size in range(2, min(n, d+1)+1):
        for cup in combinations(range(n), size):
            path = list(zip(cup, cup[1:]))
            if any(time[a] >= time[b] for a, b in zip(path, path[1:])):
                continue
            # 字典的键为已出现的基向量编号集
            terms = {0: values[path[0]][0]}
            for edge in path:
                new = {}
                for mask, coef in terms.items():
                    for k, x in enumerate(values[edge][1]):
                        if not mask & (1 << k):
                            u = mask | (1 << k)
                            parity = sum(mask >> i & 1 for i in range(k+1, m))
                            new[u] = new.get(u, 0) + (-1)**parity * coef * x
                terms = new
            for mask, coef in terms.items():
                result[cup[-1]][pos[mask]] += coef
    return [[v % PRIME for v in row] for row in result]


def rank(rows):
    pivots = {}
    for row in rows:
        while any(row):
            i = next(i for i, a in enumerate(row) if a)
            if i not in pivots:
                f = pow(row[i], -1, PRIME)
                pivots[i] = [f*a % PRIME for a in row]
                break
            row = [(x-row[i]*y) % PRIME for x, y in zip(row, pivots[i])]
    return len(pivots)


def example_set():
    for k in range(2, 7):
        yield f'base-{k}', lower_example(k+2)
    for name in ('circle32 cross32 clusters32 pressure16 pressure32 nested64 '
                 'critical64 high64 circle58 overlap64 rooted17 rooted21 '
                 'triangle26 cross28 arms28').split():
        yield name, read_file(ROOT/(name+'.csv'))
    yield 'endpoint15', list(POINTS)


def read_file(path):
    with path.open(encoding='utf-8-sig', newline='') as f:
        rows = [r for r in reader(f) if r]
    if rows and [s.lower().strip() for s in rows[0]] == ['x', 'y']:
        rows.pop(0)
    return [tuple(map(int, r)) for r in rows]


def measure(points, mirror=False, weighted=False, brute=False, seed=17, full=True):
    n = len(points)
    if n < 2:
        raise ValueError("至少需要两个点")
    m = len(max_convex(points))-1
    if m > 14:
        raise ValueError("此复核程序只用于 m <= 14 的小例子")
    edges = events(points)
    if mirror:
        edges.reverse()
    rng = Random(seed)
    values = {e: (rng.randrange(PRIME) if weighted else 1,
                  [rng.randrange(PRIME) for _ in range(m)]) for e in edges}
    d = m if full else min(3, m)
    masks, _ = slots(m, d)
    rows, gens = sweep(n, edges, m, d, values)
    if brute:
        assert rows == direct(n, edges, m, d, values)
    def subrank(a, k):
        return rank([[x for s, x in zip(masks, row) if s.bit_count() <= k] for row in a])
    out = [subrank(rows, k) for k in range(d+1)]
    gen = [subrank(gens, k) for k in range(d+1)]
    return m, out, gen


def check_examples():
    count = full = test_rows = 0
    for name, points in example_set():
        n = len(points)
        for rev in (False, True):
            m, out, gen = measure(points, mirror=rev)
            low = [min(n, sum(comb(m, h) for h in range(k+1)))
                   for k in range(min(m, 3)+1)]
            assert out[:len(low)] == low, (name, rev, out)
            assert all(x >= y for x, y in zip(gen, low)), (name, rev, gen)
            count += 1
            full += int(out[-1] == n)
            test_rows += len(low)
    print(f'Examples: {count} directions, {test_rows} low ranks, {full} full row ranks.')


def check_small():
    rng = Random(102938)
    trials = 0
    for n in range(2, 10):
        for it in range(18):
            points = [(i, rng.randrange(10**7)) for i in range(n)]
            for weighted in (True, False):
                m, out, gen = measure(points, mirror=bool(it % 2), weighted=weighted,
                                      brute=True, seed=trials+1, full=False)
                for k, value in enumerate(out):
                    goal = min(n, sum(comb(m, h) for h in range(k+1)))
                    assert value == goal and gen[k] >= goal
                trials += 1
    print(f'Chain enumeration and sweep agreed in {trials} tests.')


def check_cover():
    cases = 0
    for m in range(3, 45):
        counts = {}
        for a, b, c in combinations(range(m), 3):
            pair = (a, b) if (a < m//2) == (b < m//2) else (b, c)
            counts[pair] = counts.get(pair, 0)+1
        ordered = sorted(counts.values(), reverse=True)
        got = 0
        for t in range(1, comb(m, 3)+1):
            if t % 2 == 1 and t//2 < len(ordered):
                got += ordered[t//2]
            assert got >= t
            assert 1+m+comb(m, 2)+t-2*min(len(ordered), (t+1)//2) >= 2*m
            cases += 1
    print(f'Two-part coverings: {cases} cases.')


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument('--test', action='store_true')
    p.add_argument('--load', type=Path)
    p.add_argument('--low', action='store_true')
    args = p.parse_args()
    if args.test:
        check_small()
        check_cover()
        check_examples()
    if args.load:
        pts = read_file(args.load)
        for rev in (False, True):
            m, out, gen = measure(pts, mirror=rev, full=not args.low)
            print(f'N={len(pts)} m={m} reflected={rev} ranks={out} generators={gen}')
    if not args.test and not args.load:
        p.print_help()


if __name__ == '__main__':
    main()
