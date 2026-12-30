"""共端点图的外积秩和弦侧条件下的精确界。Python 3.10+，只用标准库。"""
from argparse import ArgumentParser
from itertools import combinations, permutations
from math import comb
from random import Random

from cup_exterior import PRIME, events, example_set, rank
from convex_check import hull

SIX = list(enumerate([0, 2, 5, 5, 2, 0]))


def lengths(n, order):
    """分别递推固定左端点的杯和固定右端点的帽。"""
    up, down = ([[-n]*n for _ in range(n)] for _ in range(2))
    for i in range(n):
        up[i][i] = down[i][i] = 0
    for i, j in order:
        for a in range(i+1):
            up[a][j] = max(up[a][j], up[a][i]+1)
        for b in range(j, n):
            down[i][b] = max(down[i][b], down[j][b]+1)
    return up, down


def classify(n, order):
    up, down = lengths(n, order)
    heights = {(i, j): up[i][j]+down[i][j] for i, j in order}
    shape = tuple(max(down[i][j] for i, j in order if up[i][j] >= k)
                  for k in range(1, max(map(max, up))+1))
    return heights, shape


def components(n, heights, m):
    color = list(range(n))
    cells = [None]*(m+3)
    for h in range(m+2, 1, -1):
        for (i, j), k in heights.items():
            if k == h or (k > h and h == m+2):
                old = color[i]
                color = [color[j] if x == old else x for x in color]
        cells[h] = len(set(color))
    return cells[2:]


def forest(n, heights, m):
    """给出确实相互独立的一组边和列。第一个分量是列的二进制下标。"""
    color = list(range(n))
    pairs = []
    for h in range(m+1, 1, -1):
        start = 1 << (h-2)
        j = start
        for (a, b), k in heights.items():
            if k < h or color[a] == color[b]:
                continue
            pairs.append((j, a, b))
            old = color[a]
            color = [color[b] if i == old else i for i in color]
            j += 1
            if j == 2*start:
                break
    return pairs


def witness(n, heights, m, seed):
    rng = Random(seed)
    mat = [[1]+[0]*((1 << m)-1) for _ in range(n)]
    for (i, j), k in heights.items():
        z, val = rng.randrange(1, PRIME), 1
        for t in range(1, 1 << min(m, k-1)):
            val = val*z % PRIME
            mat[j][t] = (mat[j][t]+val) % PRIME
            mat[i][t] = (mat[i][t]-val) % PRIME
    r = rank(mat)
    cc = components(n, heights, m)
    f = forest(n, heights, m)
    assert len({i for i, _, _ in f}) == len(f)
    assert all(i.bit_length() < heights[a, b] for i, a, b in f)
    assert 1+len(f) == r == min(1 << m, min(n-c+(1 << j) for j, c in enumerate(cc)))
    return cc, r


def check_lengths():
    rng = Random(140623)
    cases = sets = 0
    for n in range(2, 10):
        for _ in range(12):
            pts = [(i, rng.randrange(10**8)) for i in range(n)]
            heights, _ = classify(n, events(pts))
            ref = {e: 0 for e in heights}
            for k in range(2, n+1):
                for v in combinations(range(n), k):
                    sets += 1
                    if len(hull([pts[i] for i in v])) == k:
                        ref[v[0], v[-1]] = k
            assert ref == heights
            for m in (1, 2, 3, 4, 5):
                witness(n, heights, m, cases+100)
                cases += 1
    return sets, cases


def mixed(groups, sign):
    """输入一组纵坐标表，每组保持相邻横坐标差 1，组间三点的转向为 sign。"""
    width = sum(map(len, groups))
    bound = max([0]+[abs(y-x) for g in groups for x, y in zip(g, g[1:])])
    step = 8*(bound+1)*(width+1)
    result = []
    for i, g in enumerate(groups):
        y = 0 if not result else result[-1]+sign*(i*step-step//2)
        result.extend(y+v-g[0]+sign*i*step*j for j, v in enumerate(g))
    return result


def parabola(k, sign):
    return [sign*i*i for i in range(k)]


def sharp(a, b):
    """最长杯为 a 个点，最长帽为 b 个点，且没有交错在同一弦上下的内点。"""
    if min(a, b) < 2:
        raise ValueError('a,b >= 2')
    if b % 2 == 0:
        groups = [parabola(a, 1) for _ in range(b//2)]
    elif a % 2 == 0:
        return [(x, -y) for x, y in sharp(b, a)]
    else:
        middle = mixed([parabola(3, -1) for _ in range(a//2)]+[[0]], 1)
        groups = [middle]+[parabola(a, 1) for _ in range((b-3)//2)]
    return list(enumerate(mixed(groups, -1)))


def signs(p):
    t = {}
    for i, j, k in combinations(range(len(p)), 3):
        d = ((p[j][0]-p[i][0])*(p[k][1]-p[i][1])
             - (p[k][0]-p[i][0])*(p[j][1]-p[i][1]))
        assert d != 0 and ((i, k) not in t or t[i, k] == (d > 0))
        t[i, k] = d > 0
    return t


def audit_word(n, f, brute=False):
    """枚举或动态规划求两种最大单色链长。"""
    def size(l, r, sign):
        if l == r:
            return 1
        if brute:
            for k in range(r-l+1, 1, -1):
                if any(all(f[i, j] == sign for i, _, j in combinations(S, 3))
                       for S in combinations(range(l, r+1), k)):
                    return k
            raise AssertionError()
        D = {}
        for j in range(l+1, r+1):
            for i in range(l, j):
                D[i, j] = 1+max([1]+[D[h, i] for h in range(l, i) if f[h, j] == sign])
        return max(D.values())
    a, b = size(0, n-1, True), size(0, n-1, False)
    assert n*2 <= a*b
    if brute and n > 2:
        u = f[0, n-1]
        j = max([1]+[i for i in range(2, n-1) if f[0, i] != u])
        assert all(f[p, q] == u for p in range(j) for q in range(j+1, n))
        assert any(size(0, t, u)+size(t+1, n-1, u) <= (a if u else b)
                   for t in (j-1, j))
    return a, b


def check_words():
    total = []
    for n in range(2, 10):
        now = 0
        # 每个相邻间隙排在一个全序里。枚举其排列，再检查四点条件。
        for s in permutations(range(n-1)):
            f = {(i, j): s[i] < s[j-1] for i, j in combinations(range(n), 2)
                 if i+1 < j}
            if any(f[i, k] == f[j, l] != f[i, l] for i, j, k, l in combinations(range(n), 4)):
                continue
            audit_word(n, f, brute=True)
            now += 1
        total.append(now)
    return total


def check_sharp(top):
    count = 0
    for a in range(2, top+1):
        for b in range(2, top+1):
            p = sharp(a, b)
            assert len(p) == a*b//2
            assert audit_word(len(p), signs(p)) == (a, b)
            heights, shape = classify(len(p), events(p))
            assert shape == (b-1,)+(1,)*(a-2)
            assert max(heights.values()) == max(a, b)
            count += 1
    return count


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--test', action='store_true')
    parser.add_argument('--top', type=int, default=12)
    parser.add_argument('--make', type=int, nargs=2, metavar=('A', 'B'))
    params = parser.parse_args()
    if params.make:
        pts = sharp(*params.make)
        print('x,y')
        for i, j in pts:
            print(f'{i},{j}')
    if params.test:
        heights, shape = classify(6, events(SIX))
        assert shape == (3, 1) and max(heights.values()) == 4
        wrong = 1+sum(comb(r+s, r+1) for r, s in enumerate(shape))
        assert wrong == 5
        print('Six points, shape', shape, 'proposed capacity', wrong)
        forms, rs = check_lengths()
        print(f'{forms} subsets checked via convex hull, {rs} rank tests.')
        count = 0
        for name, points in example_set():
            for order in (events(points), events(points)[::-1]):
                h, _ = classify(len(points), order)
                m = max(h.values())-1
                cc, r = witness(len(points), h, m, 20261230+count)
                if name == 'base-5' and count % 2 == 0:
                    print(f'{name}: components {cc}, rank {r}')
                assert r == len(points)
                count += 1
        print(f'{count} example directions.')
        print('Numbers of sign tables:', check_words())
        print('Sharp constructions:', check_sharp(params.top))
    if not params.make and not params.test:
        parser.print_help()


if __name__ == '__main__':
    main()
