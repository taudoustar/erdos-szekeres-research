"""Integer examples for 最大多边形的支撑点比例.md. Python 3.10+.

python support_fraction.py --test
python support_fraction.py 9 --full --csv supports256.csv
python support_fraction.py 13 --pairs 1 --build-only
"""
from argparse import ArgumentParser
from csv import writer
from dataclasses import dataclass
from itertools import combinations
from math import comb
from pathlib import Path
from random import Random

from rotation_balls import edges, length, polygon


@dataclass(frozen=True)
class Row:
    pts: tuple
    red: tuple

    def __len__(self):
        return len(self.pts)

    def flip(self):
        x, y = self.pts[-1]
        return Row(tuple((x-u, y-v) for u, v in reversed(self.pts)),
                   tuple(not b for b in reversed(self.red)))

    def shear(self, s):
        return Row(tuple((x, y+s*x) for x, y in self.pts), self.red)


def merge(rows, slopes, verify):
    """All slopes between earlier groups and group j are within 1/4
    of slopes[j-1]. Each argument begins at the origin."""
    assert len(slopes)+1 == len(rows)
    pts = []
    red = []
    h = 0
    for j, r in enumerate(rows):
        assert r.pts[0] == (0, 0)
        d = max(x+abs(y) for x, y in r.pts)
        if j == 0:
            x = y = 0
        else:
            s = slopes[j-1]
            x = 16*(s+1)*(1+h+d)
            y = s*x
            if verify:
                assert all(4*abs(y+v-b-s*(x+u-a)) < x+u-a
                           for u, v in r.pts for a, b in pts)
        red.extend(r.red)
        pts.extend((x+u, y+v) for u, v in r.pts)
        h = x+abs(y)+d
    return Row(tuple(pts), tuple(red))


BASE = ((0, 0), (1, -5), (2, -12), (22, -11), (23, -18), (24, -23))


def pascal(a, b, w, verify):
    if not a or not b:
        return Row(((0, 0),), (a != 0,))
    if w and a == b == 2:
        return Row(tuple((x, w*y) for x, y in BASE), (True,)*3+(False,)*3)
    l = pascal(a-1, b, w, verify)
    r = pascal(a, b-1, w, verify)
    both = merge((l, r), (2*w+2*(a+b),), verify)
    return Row(both.pts, (True,)*len(l)+(False,)*len(r))


def special(m, a, verify):
    def P(i, j):
        return pascal(i, j, 0, verify).shear(4)

    L = P(a-1, m-a+1)
    D = P(a-1, m-a)
    U = P(a, m-a-1)
    Z = P(a+1, m-a-1)
    A = P(a+2, m-a-2)
    core = merge((L, D, U), (2*m+10, 2*m+12), verify)
    r = merge((core, Z), (2*m+8,), verify)
    g = merge((A, r), (1,), verify)
    assert len(g) == sum(comb(m, i) for i in range(a-1, a+3))
    assert sum(g.red) == sum(comb(m-1, i-1) for i in range(max(1, a-1), a+3))
    if verify:
        assert all(0 < y-v < (2*m+14)*(x-u)
                   for (u, v), (x, y) in zip(g.pts, g.pts[1:]))
    return g


def amounts(m, pairs):
    assert 1 <= pairs and 8*pairs <= m
    L = 4*pairs
    fees = [comb(m-2, 4*j+1) for j in range(pairs)]
    gain = sum(comb(m-4, i-2) for i in range(L, m-L+1))
    return sum(fees), max(fees), gain


def example(m, pairs, verify):
    width = 2*m+16
    T = width*pairs
    w = 32*(T+1)
    left = [special(m, 4*j+1, verify).shear(j*width) for j in range(pairs)]
    right = [g.flip() for g in reversed(left)]
    L = 4*pairs
    mid = [pascal(i, m-i, w, verify) for i in range(L, m-L+1)]
    c = merge(mid, tuple(2*w+2*m+4*i for i in range(1, len(mid))), verify)
    big = left+[c]+right
    whole = merge(big, tuple(2*w+10*m+4*i for i in range(1, len(big))), verify)
    assert len(whole) == 2**m and sum(whole.red)*2 == len(whole)
    return whole


def events(seq):
    return seq+[[(j, i) for i, j in g] for g in seq]


def supports(n, seq, k):
    """All support sets of k-gons. Track the latest possible starting
    event for a walk of each length through two rounds of angular events."""
    turns = events(seq)
    width = len(turns)
    out = [0]*width
    empty = -2*width
    for root in range(n):
        best = [[empty]*k for _ in range(n)]
        cover = [0]*(width+1)
        for t, group in enumerate(turns+turns):
            for i, j in group:
                if i == root:
                    best[j][1] = t
                elif j == root:
                    a = best[i][k-1]
                    if t >= width and a > t-width:
                        # Covered positions run from t+1 through a+width.
                        cover[t-width+1] += 1
                        if a < width:
                            cover[a+1] -= 1
                        else:
                            cover[0] += 1
                            cover[a-width+1] -= 1
                else:
                    u, v = best[i], best[j]
                    for d in range(1, k-1):
                        if u[d] > v[d+1]:
                            v[d+1] = u[d]
        value = 0
        for i in range(width):
            value += cover[i]
            if value:
                out[i] |= 1 << root
    return out


def describe(masks):
    """Minimum, maximum and least overlap of two members, plus count."""
    ms = list(set(masks))
    sizes = [s.bit_count() for s in ms]
    overlap = min((u & v).bit_count() for u in ms for v in ms)
    return min(sizes), max(sizes), overlap, len(ms)


def check(k, pairs, mode="full"):
    m = k-1
    fee, high, gain = amounts(m, pairs)
    row = example(m, pairs, mode != "build")
    n = len(row)
    print("k, points, pairs, excess, largest summand, center gain",
          k, n, pairs, fee, high, gain, flush=True)
    if mode == "build":
        return row
    seq = edges(row.pts)
    c = polygon(n, seq)
    vals = [polygon(n//2, edges([p for p, b in zip(row.pts, row.red) if b == color]))
            for color in [True, False]]
    print("convex", c, vals, "intervals", 2*len(seq), flush=True)
    assert c == k and vals == [k-1]*2
    if mode == "full":
        masks = supports(n, seq, k)
        mn, mx, overlap, num = describe(masks)
        print("support sizes", mn, mx, "overlap", overlap, "distinct", num,
              "horizontal", masks[0].bit_count(), masks[len(seq)].bit_count(), flush=True)
        assert all(masks[i].bit_count() == n//2+fee for i in (0, len(seq)))
        assert (masks[0] | masks[len(seq)]) == (1 << n)-1
        assert mn >= n//2+fee-max(0, high-gain)
        if gain >= high:
            assert (mn, overlap) == (n//2+fee, 2*fee)
    return row


def table(n, groups):
    dp = [[0]*n for _ in range(n)]
    for g in groups:
        for i, j in g:
            dp[i][j] = max(dp[i][j], 1)
            for b in range(i):
                if dp[b][i]:
                    dp[b][j] = max(dp[b][j], dp[b][i]+1)
    return dp


def check_special(m, a):
    g = special(m, a, True)
    b, p = a-1, a+2
    f = comb(m-2, a)
    n, seq = len(g), edges(g.pts)
    assert length(n, seq) == p and length(n, reversed(seq)) == m-b
    u, v = table(n, seq), table(n, reversed(seq))
    left, right = set(), set()
    for i, j in combinations(range(n), 2):
        w = u[i][j]+v[i][j]
        assert w <= m+1
        if w == m+1:
            left.add(i)
            right.add(j)
        if u[i][j] == p:
            left.add(i)
        if v[i][j] == m-b:
            right.add(j)
    assert len(left) == sum(comb(m-1, i) for i in range(b, p+1))
    assert len(right) == f+sum(comb(m-1, i) for i in range(max(0, b-1), p))
    assert len(left & right) == f
    for col in (True, False):
        pts = [x for x, r in zip(g.pts, g.red) if r == col]
        arcs = edges(pts)
        assert length(len(pts), arcs) <= p-col
        assert length(len(pts), reversed(arcs)) <= m-b-(not col)
        assert polygon(len(pts), arcs) <= m


def cross_check(pts):
    # Independent enumeration, including configurations with parallel edges.
    seq = edges(pts)
    n = len(pts)
    k = polygon(n, seq)
    def convex(w):
        for i in w:
            x, y = pts[i]
            for j in w:
                if i == j:
                    continue
                u, v = pts[j]
                if all((u-x)*(pts[h][1]-y) > (v-y)*(pts[h][0]-x) for h in w if h != i and h != j):
                    break
            else:
                return False
        return True
    circles = [w for w in combinations(range(n), k) if convex(w)]
    assert circles and not any(convex(w) for w in combinations(range(n), k+1))
    pos = list(range(n))
    for g, mask in zip(events(seq), supports(n, seq, k), strict=True):
        roots = {min(w, key=pos.__getitem__) for w in circles}
        assert sum(1 << v for v in roots) == mask
        for i, j in g:
            assert pos[i]+1 == pos[j]
            pos[i], pos[j] = pos[j], pos[i]


def default_pairs(m):
    return max(1, (m-3)//8)


def test(deep=False):
    rng = Random(391)
    count = 0
    cross_check(BASE)
    for n in range(3, 12):
        for _ in range(30):
            pts = []
            for x in range(n):
                while True:
                    y = rng.randrange(1000)
                    if all((y-v)*(u-a) != (x-u)*(v-b)
                           for (a, b), (u, v) in combinations(pts, 2)):
                        pts.append((x, y))
                        break
            cross_check(pts)
            count += 1
    print("support sweeps checked by exhaustive enumeration", count+1, flush=True)
    count = 0
    for m in range(3, 9):
        for a in range(1, m-1):
            check_special(m, a)
            count += 1
    print("four-layer blocks checked", count, flush=True)
    for m in range(8, 501):
        z, high, gain = amounts(m, default_pairs(m))
        assert z >= high and gain >= high
    print("center inequality checked through m=500", flush=True)
    check(9, 1)
    if deep:
        check(10, 1)


def main():
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("k", nargs="?", type=int, help="maximum polygon size, at least 9")
    ap.add_argument("--pairs", type=int)
    ap.add_argument("--csv", type=Path)
    ap.add_argument("--test", action="store_true")
    ap.add_argument("--deep", action="store_true")
    mode = ap.add_mutually_exclusive_group()
    mode.add_argument("--full", action="store_true", help="also compute all support sets")
    mode.add_argument("--build-only", action="store_true", help="skip the quadratic and cubic checks")
    args = ap.parse_args()
    if args.test:
        test(args.deep)
        return
    if args.k is None or args.k < 9:
        ap.error("specify k >= 9, or --test")
    m = args.k-1
    pairs = default_pairs(m) if args.pairs is None else args.pairs
    if not 1 <= pairs <= m//8:
        ap.error("the number of pairs must lie between 1 and (k-1)//8")
    row = check(args.k, pairs, "build" if args.build_only else "full" if args.full else "basic")
    if args.csv:
        with args.csv.open("w", encoding="utf-8", newline="") as fp:
            out = writer(fp)
            out.writerow(["x", "y", "color"])
            for (x, y), b in zip(row.pts, row.red):
                out.writerow([x, y, "red" if b else "blue"])


if __name__ == "__main__":
    main()

