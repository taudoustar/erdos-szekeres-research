"""Checks for 中间坐标与分界费用.md. Python >= 3.10, standard library."""
import argparse
from collections import deque
from functools import lru_cache
from itertools import combinations, product
from pathlib import Path


def price(m):
    """Minimum charge when a segment needs m terminal parts."""
    assert m >= 1
    k = m.bit_length()
    return k*m - (1 << k) + 1


def bound(h):
    """Largest side left by the binary splitting argument."""
    assert h >= 1
    lo, hi = 1, h+1
    while hi > lo+1:
        m = (lo+hi)//2
        if price(m) < h:
            lo = m
        else:
            hi = m
    return h*h*lo


def cheap_weights(length, width):
    """One integer on each gap. Indexing here counts vertices."""
    if length <= width:
        return [0]*(length-1)
    depth = (length-1)//width
    k = ((depth+1)//2)*width
    return (cheap_weights(k, width) + [depth]
            + cheap_weights(length-k, width))


def check_tree():
    count = 0
    for width in range(1, 13):
        best = [None, 0]
        for length in range(1, 121):
            m = (length-1)//width+1
            w = cheap_weights(length, width)
            if length > 1:
                best.append(m-1+min(best[x]+best[length-x] for x in range(1, length)))
            assert len(w) == length-1
            assert sum(w) == price(m) == best[length]
            for a in range(length):
                peak = 0
                for t in range(a, length-1):
                    peak = max(peak, w[t])
                    assert peak >= (t+1-a)//width
                    count += 1
    for h in range(1, 1001):
        l = bound(h)
        m = l//(h*h)
        assert price(m) < h <= price(m+1)
        assert sum((m-1)//i for i in range(1, h+1)) < h
        assert max(k*m - (1 << k) + 1 for k in range(1, 15)) == price(m)
    print('gap intervals', count, 'bounds', 1000)


def sample():
    # Each row is the order after reversing one more threshold class.
    path = Path(__file__).with_name('middle4.txt')
    points = set(product(range(4), repeat=3))
    lines = [[tuple(map(int, s)) for s in row.split()]
             for row in path.read_text(encoding='ascii').splitlines()]
    assert len(lines) == 9
    assert all(len(row) == 64 and set(row) == points for row in lines)
    order = lines[0]
    ranks = [{p: i for i, p in enumerate(row)} for row in lines+[order[::-1]]]
    edge = {}
    f = {p: [p[i-1]-1 for i in range(3)] for p in order}
    for x, y in combinations(order, 2):
        directions = [int(t[x] > t[y]) for t in ranks]
        assert directions == sorted(directions)
        k = directions.index(1)-1
        i, d = divmod(k, 3)
        assert x[i] <= d < y[i]
        edge[x, y] = k
        if y[i] == x[i]+1 and y[i-1] <= x[i-1] and y[i-2] <= x[i-2]:
            f[y][i] = max(f[y][i], f[x][i])
    triples = 0
    for x, y, z in combinations(order, 3):
        s, t = edge[x, y], edge[y, z]
        assert min(s, t) <= edge[x, z] <= max(s, t)
        triples += 1
    for x in order:
        for i in range(3):
            assert 0 <= x[i-1]-f[x][i] < 2
    checks = 0
    for x, y in combinations(order, 2):
        for i in range(3):
            if y[i] == x[i]+1 and y[i-1] <= x[i-1] and y[i-2] <= x[i-2]:
                assert f[x][i] <= f[y][i]
                checks += 1
    print('side 4: points', len(points), 'pairs', len(edge), 'triples', triples,
          'score comparisons', checks)


# A subconfiguration of [0,4]^3; no score or coloring is supplied to the search.
CORE = tuple(tuple(map(int, s)) for s in """
142 213 221 222 230 233 240 242 302 311 313 320
321 322 330 332 340 400 403 411 412 420 421 431
""".split())

# Three bits record x before y in the original order and in the two
# orders obtained by reversing all colors < 1 and all colors < 2.
FORWARD = (1, 3, 7)
MASKS = FORWARD + tuple(u ^ 7 for u in FORWARD)


def initial(x, y):
    choices = set()
    for u, v, flip in ((x, y, 0), (y, x, 7)):
        for i in range(3):
            if u[i] >= v[i]:
                continue
            # Use just one unchanged coordinate, one step forward, and
            # a drop of at least two in its predecessor.
            if (v[i] == u[i]+1 and u[i-1] >= v[i-1]+2 and u[i-2] == v[i-2]):
                continue
            choices.add(FORWARD[i] ^ flip)
    return frozenset(choices)


@lru_cache(None)
def through(xy, yz):
    """All signs allowed for x,z by transitivity in each of the three orders."""
    return frozenset(w for w in MASKS if any(
        ((u ^ w) & (v ^ w)) == 0 for u in xy for v in yz))


def search(points):
    n = len(points)
    pairs = list(combinations(range(n), 2))
    domains = [[initial(x, y) for y in points] for x in points]
    nodes = 0

    def visit(d, queue):
        nonlocal nodes
        nodes += 1
        while queue:
            i, j = queue.popleft()
            for k in range(n):
                if k in (i, j):
                    continue
                for a, b in ((i, j), (j, i)):
                    new = d[a][k] & through(d[a][b], d[b][k])
                    if not new:
                        return False
                    if new != d[a][k]:
                        d[a][k] = new
                        d[k][a] = frozenset(v ^ 7 for v in new)
                        queue.append((a, k))
        step = min(((len(d[i][j]), i, j) for i, j in pairs
                    if len(d[i][j]) > 1), default=None)
        if step is None:
            return True
        _, i, j = step
        for u in sorted(d[i][j]):
            child = [row[:] for row in d]
            child[i][j] = frozenset([u])
            child[j][i] = frozenset([u ^ 7])
            if visit(child, deque([(i, j)])):
                return True
        return False

    return visit(domains, deque(pairs)), nodes


def check_core():
    assert len(set(CORE)) == 24 and all(0 <= z < 5 for p in CORE for z in p)
    # Independently check the three-order representation on all triples.
    for s, t, l in product(range(3), repeat=3):
        allowed = FORWARD[l] in through(frozenset([FORWARD[s]]),
                                         frozenset([FORWARD[t]]))
        assert allowed == (min(s, t) <= l <= max(s, t))
    ok, nodes = search(CORE)
    assert not ok
    print('side 5: inconsistent subset', len(CORE), 'search nodes', nodes)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--test', action='store_true')
    ap.add_argument('--h', type=int, default=11)
    args = ap.parse_args()
    if args.h <= 0:
        ap.error('h must be positive')
    if not __debug__:
        ap.error('run without -O')
    if args.test:
        sample()
        check_core()
        check_tree()
    print('h', args.h, 'tree upper bound', bound(args.h))


if __name__ == '__main__':
    main()
