"""Four fixed choices for the 32-point example of Grenfell et al.

Source for the labelled order type and weights: Table 2 of
https://hexagonmath.org/pdf/2612.08913 (Halving fails for convex polygons).
Run with Python >=3.10, no dependencies. The order type is stored as a
compressed bit per increasing triple. To check against transcribed data, add
--csv TABLE.csv with headerless rows i,x,y[,w,w*,u] in the paper's order.
"""
import argparse
import base64
from collections import Counter
import csv
from itertools import combinations
import zlib


SIGNS = (
    'eNp9UbFKA0EQnc0Jl9icWFmIe4XY+AuRNZWWVuJn2EvYwxQWFvmE/IhgIIVlClsh'
    'AYtgoV5QyJrbu+dMEnMWpwO7sDPz5r15ux8gjzU+FAoyGA2BCVwIFyE1mKLQeIY'
    'HLICEODZbp9sNqt2q8UGA4tKgHyLLgQIggKeEgMEA3qKHd0alVIaiuPHEjRrdGZDB'
    'B0gZroUhEjaLe4b014AabVBCIQY/DF6JOu6qZkgUUbjsZSm8Wlek38CJqBH3jn9p4'
    'dBTpJHoSSw68AYP+BIwU62jvrgLWjC7v3ZbmKPxZnmt3LCJ1XPa4u+rLDAEWwBX1'
    'o/5hMP/xgOa0RlXfFmJ+QS9agQbwMmiTG7J4hWyVgmedbbaVy2fF/VIXvz9PP4xc'
    '1ZczEfZ/MSyH+2Zmbzs8i+OZ5i3Dgnu6PP6XCG9Els7/F+uKWx3ezvNyEffIak0Bw=='
)
WEIGHTS = (323, 305, 263, 293, 287, 305, 305, 287, 293, 293, 293, 287, 287,
           287, 299, 299, 300, 300, 288, 288, 288, 306, 282, 360, 288, 288,
           360, 288, 282, 162, 378, 378)
CHOICES = (0x7cf97240, 0x8306adbd, 0x7cf96182, 0x83069e7e)


def order_type():
    raw = zlib.decompress(base64.b64decode(SIGNS))
    assert len(raw) == 620
    return {t: (raw[i//8] >> (7-i%8)) & 1
            for i, t in enumerate(combinations(range(32), 3))}


def from_table(path, signs):
    with open(path, newline='', encoding='utf-8-sig') as f:
        rows = [tuple(map(int, r)) for r in csv.reader(f)]
    assert [r[0] for r in rows] == list(range(1, 33))
    if all(len(r) >= 5 for r in rows):
        assert tuple(r[4] for r in rows) == WEIGHTS
    for (i, j, k), bit in signs.items():
        (x,y), (u,v), (r,s) = [rows[t][1:3] for t in (i,j,k)]
        d = (u-x)*(s-y) - (v-y)*(r-x)
        assert d and (d > 0) == bit
    print('Input agrees on all 4,960 triples.')


def bits(mask):
    while mask:
        low = mask & -mask
        yield low.bit_length()-1
        mask ^= low


def convex_fours(signs):
    # In general position the product of the four increasing-triple signs
    # is positive precisely when the four points are in convex position.
    return {sum(1 << i for i in a) for a in combinations(range(32), 4)
            if sum(signs[t] for t in combinations(a, 3)) % 2 == 0}


def extend(family):
    return {x | (1 << j)
            for x in family for j in range(x.bit_length(), 32)
            if all(((x | (1 << j)) ^ (1 << i)) in family for i in bits(x))}


def independent(edges, floor=15, width=15):
    """Enumerate all edge-free masks of size at least floor exactly once.

    The low width bits index a bitset of possible left subsets. For each
    right subset, take the union of forbidden left subsets over its submasks.
    """
    full = (1 << (1 << width))-1
    present = [full // (1+(1 << (1 << i))) << (1 << i) for i in range(width)]
    no = [0]*(1 << (32-width))
    for edge in edges:
        left = full
        for i in bits(edge & ((1 << width)-1)):
            left &= present[i]
        no[edge >> width] |= left
    for j in range(32-width):
        step = 1 << j
        for z in range(len(no)):
            if z & step and no[z] != full:
                no[z] |= no[z-step]
    levels = [0]*(width+1)
    for a in range(1 << width):
        levels[a.bit_count()] |= 1 << a
    for i in reversed(range(width)):
        levels[i] |= levels[i+1]
    for z, forbidden in enumerate(no):
        h = max(0, floor-z.bit_count())
        if forbidden != full and h <= width:
            for a in bits(levels[h] & ~forbidden):
                yield a | (z << width)


def audit(path=None, quick=False):
    signs = order_type()
    if path:
        from_table(path, signs)
    hexagons = extend(extend(convex_fours(signs)))
    assert len(hexagons) == 21833 and not extend(hexagons)
    for s in CHOICES:
        assert s.bit_count() == 16 and all((s & t) != t for t in hexagons)
    counts = [sum(s >> i & 1 for s in CHOICES) for i in range(32)]
    assert counts == [2 + (i == 13) - (i == 0) for i in range(32)]
    for x, y, missing, twice in ((CHOICES[0], CHOICES[1], 2, 14),
                                  (CHOICES[2], CHOICES[3], 1, 2)):
        assert x & y == 1 << (twice-1)
        assert x | y == ((1 << 32)-1) ^ (1 << (missing-1))
    print('21,833 hexagons, no heptagon. Four valid choices, defect at label 1.')
    if quick:
        return
    masks = set()
    sizes, weights = Counter(), Counter()
    for s in independent(hexagons):
        sizes[s.bit_count()] += 1
        weights[sum(WEIGHTS[i] for i in bits(s))] += 1
        if s.bit_count() == 16:
            masks.add(s)
    assert sizes == {16: 15993, 15: 347583}
    assert sum(WEIGHTS) == 9542 and max(weights) == 4765 and weights[4765] == 632
    assert sum(sorted(WEIGHTS)[-14:]) == 4511
    full = (1 << 32)-1
    assert all(full ^ s not in masks for s in masks)
    membership = [0]*32
    for j, s in enumerate(masks):
        for i in bits(s):
            membership[i] |= 1 << j
    assert min((x & y).bit_count() for x,y in combinations(membership,2)) == 458
    assert min((x & ~y).bit_count() for x in membership for y in membership if x!=y) == 388
    assert len(set(membership)) == 32
    print('15,993 sets of size 16, 347,583 of size 15, none larger. '
          'No complementary pair. Maximum weight 4,765/9,542.')
    print('Any prescribed pair occurs together at least 458 times, '
          'in either specified one-in one-out order at least 388 times.')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--csv')
    parser.add_argument('--quick', action='store_true')
    args = parser.parse_args()
    audit(args.csv, args.quick)
