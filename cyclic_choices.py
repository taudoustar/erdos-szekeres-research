"""Check the cyclic potential on the 32-point order type in candidates32.py.

Python 3.10+, standard library. With --csv use the Table 2 coordinates in
the format accepted by candidates32.py. No external data is needed.
"""
import argparse
from collections import Counter
import csv
from itertools import combinations
from candidates32 import bits, convex_fours, extend, from_table, independent, order_type
from cyclic_labels import encode

X_ORDER = (1, 17, 18, 19, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13,
           14, 15, 21, 20, 25, 23, 22, 26, 24, 27, 28, 29, 30, 31, 32, 16)
CHOICES = (0x7cfaa182, 0x83055e7e, 0x75fa6118, 0x8a059ee5)
SEVEN = sum(1 << (i-1) for i in (1, 15, 16, 17, 18, 22, 32))


def pair_order(signs):
    """A linear extension of increasing slope on incident edges.

    For i < j < k in x order, a positive orientation gives
    slope(ij) < slope(ik) < slope(jk). Independent pairs commute.
    """
    edges = list(combinations(range(32), 2))
    after = {e: [] for e in edges}
    indegree = Counter()
    for i, j, k in combinations(range(32), 3):
        t = tuple(X_ORDER[v]-1 for v in (i, j, k))
        odd = sum(a > b for a,b in combinations(t, 2)) % 2
        u, v, w = (i,j), (i,k), (j,k)
        if signs[tuple(sorted(t))] == odd:
            u,w = w,u
        after[u].append(v)
        after[v].append(w)
        indegree[v] += 1
        indegree[w] += 1
    result = []
    queue = [e for e in edges if not indegree[e]]
    while queue:
        u = queue.pop()
        result.append(u)
        for v in after[u]:
            indegree[v] -= 1
            if indegree[v] == 0:
                queue.append(v)
    assert len(result) == len(edges)
    return [(X_ORDER[i]-1, X_ORDER[j]-1) for i,j in result]


def certificate(pairs, mask, k=5, codes=False):
    """A complete turn updates i -> j, then j -> i in the same pair order.

    A feasible potential a has finish[i] <= a[i]+k for all i. The least
    nonnegative solution is found by longest-path relaxation on the full
    turn operator minus k. A strict change on round n detects a positive cycle.
    """
    ids = list(bits(mask))
    e = [(i,j) for i,j in pairs if (mask >> i & 1) and (mask >> j & 1)]
    a = [0]*32
    for _ in ids:
        b = a.copy()
        for i,j in e:
            if b[j] <= b[i]:
                b[j] = b[i]+1
        c = b.copy()
        for i,j in e:
            if c[i] <= c[j]:
                c[i] = c[j]+1
        if all(c[i] <= a[i]+k for i in ids):
            if codes:
                pos = {i:j for j,i in enumerate(ids)}
                events = [[(pos[i],pos[j])] for i,j in e]
                words = encode([a[i] for i in ids], [b[i] for i in ids], k, events)
                return {i+1:w for i,w in zip(ids, words)}
            return True
        for i in ids:
            if c[i] > a[i]+k:
                a[i] = c[i]-k
    return False


def audit(path=None, quick=False):
    signs = order_type()
    if path:
        from_table(path, signs)
        with open(path, newline='', encoding='utf-8-sig') as f:
            rows = [tuple(map(int, r)) for r in csv.reader(f)]
        assert len({r[1] for r in rows}) == 32
        assert X_ORDER == tuple(r[0] for r in sorted(rows, key=lambda r:r[1]))
    pairs = pair_order(signs)
    assert [s.bit_count() for s in CHOICES] == [16,16,16,15]
    assert [sum(x >> i & 1 for x in CHOICES) for i in range(32)] == [1]+[2]*31
    for mask in CHOICES:
        words = certificate(pairs, mask, codes=True)
        assert len(set(words.values())) == mask.bit_count()
        assert all(len(w)==5 and w.count('1') % 2 == 0 for w in words.values())
        print(f'{mask:08x}', words)
    if quick:
        return
    hexagons = extend(extend(convex_fours(signs)))
    assert len(hexagons) == 21833
    n = 0
    good = set()
    for mask in independent(hexagons, floor=16):
        n += 1
        assert mask.bit_count() == 16
        if certificate(pairs, mask):
            good.add(mask)
    assert n == 15993 and len(good) == 3294
    assert all(mask in good for mask in CHOICES[:3])
    assert max((s & SEVEN).bit_count() for s in good) == 3
    assert (CHOICES[3] & SEVEN).bit_count() == 4
    print('3,294 of 15,993 pass. No list of 16-point cyclic choices suffices.')
    print('Four suffice with sizes 16,16,16,15.')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--csv')
    parser.add_argument('--quick', action='store_true')
    args = parser.parse_args()
    audit(args.csv, args.quick)
