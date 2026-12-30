"""Exact checks for large two-column examples. Python 3.10+, standard library."""
import argparse
import csv
from fractions import Fraction
from itertools import product

from circle_blocks import axes, circular, construct, side
from convex_check import hull, turn
from high_terms import family
from rotation_balls import C


def both_chains(row):
    """Dynamic programming in strictly monotone x order, lengths in edges."""
    n = len(row)
    if n == 1:
        return 0, 0
    direction = 1 if row[0][0] < row[1][0] else -1
    assert all(direction*(y[0]-x[0]) > 0 for x, y in zip(row, row[1:]))
    inc = [bytearray(n) for _ in row]
    dec = [bytearray(n) for _ in row]
    for j, (x, y) in enumerate(row):
        rays = sorted((Fraction(b-y, a-x), i)
                      for i, (a, b) in enumerate(row) if i != j)
        assert all(a[0] != b[0] for a, b in zip(rays, rays[1:])), "collinear triple"
        for order, dp in ((rays, inc), (reversed(rays), dec)):
            longest = 0
            for _, i in order:
                if i < j:
                    longest = max(longest, dp[i][j])
                else:
                    dp[j][i] = longest+1
    return max(map(max, inc)), max(map(max, dec))


def tree_chains(row):
    """Exact positive and negative chain lengths for high binary joins.

    The split must have the largest adjacent slope. The outermost
    pair has the smallest crossing slope once it beats all internal
    ones. Check that inequality recursively with integer products.
    """
    if len(row) <= 1:
        return 0, 0
    d = 1 if row[0][0] < row[1][0] else -1
    assert all(d*(b[0]-a[0]) > 0 for a, b in zip(row, row[1:]))
    edges = [(d*(b[1]-a[1]), d*(b[0]-a[0])) for a, b in zip(row, row[1:])]

    def solve(lo, hi):
        if lo == hi:
            return 0, 0
        mid = lo
        for j in range(lo+1, hi):
            if edges[j][0]*edges[mid][1] > edges[mid][0]*edges[j][1]:
                mid = j
        dy = d*(row[hi][1]-row[lo][1])
        dx = d*(row[hi][0]-row[lo][0])
        assert all(dy*edges[j][1] > dx*edges[j][0]
                   for j in range(lo, hi) if j != mid), "not a high join"
        a, c = solve(lo, mid)
        b, e = solve(mid+1, hi)
        return max(a+1, b), max(c, e+1)

    return solve(0, len(row)-1)


def one_side(row, query, sign):
    # All rays except the first lie in the required half-turn from the first.
    # Adjacent comparisons then imply every pairwise comparison.
    for z in query:
        assert all(sign*turn(z, row[0], y) > 0 for y in row[1:])
        assert all(sign*turn(z, x, y) > 0 for x, y in zip(row, row[1:]))


def verify(m, groups, chains=both_chains):
    w, lengths = family(m, m//2)
    q = axes(w)
    total, beta, gamma = circular(w, lengths, slow=True)
    assert total == m and len(groups) == len(w)
    vertices = [hull(row) for row in groups]
    points = [(0, 0)]
    for i, (row, length) in enumerate(zip(groups, lengths)):
        a, c = chains(row)
        assert a == abs(length)-1 and c == (m-beta[i] if a else 0)
        assert a+c <= m and len(row) == C(m, a, c)
        assert a+1+gamma[i] <= m and c+beta[i] <= m
        old = hull(points)
        one_side(row, old, 1)
        for j in range(i+1, len(groups)):
            s = side(q, i, j)
            one_side(row, vertices[j], s*length)
            assert all(s*turn(z, x, y) > 0
                       for z, x, y in product(old, vertices[i], vertices[j]))
        points.extend(row)
    # Use one representative from each of the first and last strings.
    starts = []
    pos = 2
    for group in groups:
        starts.append(pos)
        pos += len(group)
    r = m//2
    witness = [1]+starts[:r]+starts[2*r:]
    assert len(set(points)) == len(points) == 2**m
    boundary = hull(points)
    assert (0, 0) not in boundary
    by_point = {point: i for i, point in enumerate(points, 1)}
    polygon = hull([points[i-1] for i in witness])
    assert len(polygon) == m+1
    print("m", m, "points", len(points), "groups", len(w), "hull", len(boundary))
    print("sizes", [len(g) for g in groups])
    print("maximum polygon by 1-based row", [by_point[x] for x in polygon])
    return points


def main():
    if not __debug__:
        raise RuntimeError("Use ordinary Python without -O")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("m", type=int)
    parser.add_argument("--tree", action="store_true",
                        help="verify internal chains by recursive high joins")
    parser.add_argument("--save")
    parser.add_argument("--load")
    args = parser.parse_args()
    m = args.m
    if m < 3:
        parser.error("expected m >= 3")
    w, lengths = family(m, m//2)
    if args.load:
        with open(args.load, newline="", encoding="utf-8") as src:
            rows = csv.reader(src)
            assert next(rows) == ["x", "y"]
            points = [tuple(map(int, r)) for r in rows]
        assert len(points) == 2**m and points[0] == (0, 0)
        groups = []
        k = 1
        for s, b in zip(lengths, circular(w, lengths)[1]):
            size = C(m, abs(s)-1, m-b)
            groups.append(points[k:k+size])
            k += size
        assert k == len(points)
    else:
        groups = construct(w, lengths, m)
    points = verify(m, groups, tree_chains if args.tree else both_chains)
    if args.save:
        with open(args.save, "w", encoding="utf-8", newline="") as dest:
            out = csv.writer(dest)
            out.writerow(("x", "y"))
            out.writerows(points)


if __name__ == "__main__":
    main()
