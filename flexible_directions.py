"""Integer construction and checks for 递归中重选方向.md (Python 3.10+).

Run from the folder containing rotation_balls.py.
python flexible_directions.py --test [--deep]
python flexible_directions.py 8 --csv points256.csv
python flexible_directions.py --comb 7
"""
from argparse import ArgumentParser
from csv import writer
from dataclasses import dataclass
from itertools import combinations, product
from math import comb
from pathlib import Path

from rotation_balls import edges, length, polygon

# Inter-group slopes are within 1/4 of an integer. ROW is listed in x order.
GAPS = (32**3, 1, 32, 1, 32**2)
CENTERS = (2, 4, 1, 5, 3)
COST = ((0, 2), (1, 2), (2, 1), (1, 2), (2, 1), (2, 0))
SIX = (0, 1, 2, 3, 4, 5)
FIVE = (0, 1, 3, 4, 5)


def locations(gaps, slopes):
    x = y = 0
    yield (x, y)
    for g, s in zip(gaps, slopes, strict=True):
        x += g
        y += g * s
        yield (x, y)


ROW = tuple(locations(GAPS, CENTERS))


def band(i, j):
    return CENTERS[max(range(i, j), key=GAPS.__getitem__)]


def orientation(a, b, c):
    x, y = a
    z, w = b
    u, v = c
    d = (z-x)*(v-y) - (u-x)*(w-y)
    assert d
    return 1 if d > 0 else -1


def weak_obstruction(points):
    # In a weak split the signs for repeated left and repeated right
    # must be constant and opposite. This condition survives order reversal.
    n = len(points)
    for cut in range(1, n):
        seen = {orientation(points[i], points[j], points[k]) * (1 if j < cut else -1)
                for i, j, k in combinations(range(n), 3) if i < cut <= k}
        assert seen == {-1, 1}, (points, cut)


def check_template():
    for subset in (SIX, FIVE):
        weak_obstruction([ROW[i] for i in subset])
    for i, j in combinations(SIX, 2):
        x, y = ROW[i]
        u, v = ROW[j]
        assert 32 * abs(v-y-band(i, j)*(u-x)) < 7*(u-x)
    for i, j, k in combinations(SIX, 3):
        assert band(i, j) != band(j, k)
        assert (orientation(ROW[i], ROW[j], ROW[k]) > 0) == (band(i, j) < band(j, k))
    # Compute incoming cup and outgoing cap lengths without using the table.
    u, d = [0]*6, [0]*6
    for r in range(2, 7):
        for w in combinations(SIX, r):
            signs = {orientation(*(ROW[t] for t in triple)) for triple in combinations(w, 3)}
            if -1 not in signs:
                u[w[-1]] = r-1
            if 1 not in signs:
                d[w[0]] = r-1
    assert tuple(zip(u, d)) == COST


def charges(m):
    row = [0]*4
    for i in range(4, m+1):
        row.append(i-3+2*row[i-2]+4*row[i-3])
    value = row[m]
    assert 50*value-5*(1 << m)+10*m+2 == (-3, 2, 2, -8)[m % 4]*(-4)**(m//4)
    return value


@dataclass(frozen=True)
class Block:
    points: tuple
    depth: tuple


SINGLE = Block(((0, 0),), (0,))


def combine(centers, children, depth_increment):
    # Keep every slope within 1/64 of its center slope. All blocks start
    # at (0,0) and have nonnegative coordinates.
    M = max(x+y for x, y in centers)
    D = max(x+y for b in children for x, y in b.points)
    scale = 128*(M+1)*(D+1)
    groups = [tuple((scale*x+u, scale*y+v) for u, v in b.points)
              for (x, y), b in zip(centers, children, strict=True)]
    points = tuple(p for g in groups for p in g)
    depths = tuple(i+depth_increment for b in children for i in b.depth)
    assert all(x < u for (x, y), (u, v) in zip(points, points[1:]))
    return Block(points, depths), groups


class Builder:
    def __init__(self, total, check=True):
        self.total = total
        self.used = 0
        self.base = 8*(total+1)
        self.check = check
        self.pairs = 0

    def fresh(self):
        self.used += 1
        assert self.used <= self.total
        return 8*self.used

    def join(self, offset, children, labels):
        anchors = [(ROW[i][0], ROW[i][1]+offset*ROW[i][0]) for i in labels]
        whole, groups = combine(anchors, children, 1)
        if self.check:
            self.verify(offset, dict(zip(labels, groups, strict=True)))
        return whole

    def verify(self, t, groups):
        for i, j in combinations(groups, 2):
            s = t+band(i, j)
            for (x, y), (u, v) in product(groups[i], groups[j]):
                assert 4*abs(v-y-s*(u-x)) < u-x
                self.pairs += 1
        weak_obstruction([g[0] for g in groups.values()])
        # Under y-(t+3/2)x the band order is 2,3,4,5,internal,1.
        project = lambda P: 2*P[1]-(2*t+3)*P[0]
        ordered = [i for i in (0, 3, 4, 1, 2, 5) if i in groups]
        values = [project(p) for i in ordered for p in groups[i]]
        assert all(x < y for x, y in zip(values, values[1:]))
        for g in groups.values():
            for (x, y), (u, v) in zip(g, g[1:]):
                assert v-y > (t+6)*(u-x)
        # The five cuts restricted to the
        # labels present. Internal descendants always occupy rank 4.
        rank = {2: 0, 3: 1, 4: 2, 5: 3, 1: 5}
        for left, right, c in [((0,), (3, 4, 1, 2, 5), 2),
                               ((3, 4, 1, 2), (5,), 3),
                               ((3, 4), (1, 2), 1),
                               ((3,), (4,), 5), ((1,), (2,), 4)]:
            a, b = (sorted(set(v) & groups.keys()) for v in (left, right))
            if not a or not b:
                continue
            assert max(a) < min(b) or max(b) < min(a)
            assert {band(*sorted((i, j))) for i, j in product(a, b)} == {c}
            inside = {rank[band(i, j)] for v in (a, b) for i, j in combinations(v, 2)}
            if any(len(groups[i]) > 1 for i in a+b):
                inside.add(4)
            assert all(r < rank[c] for r in inside) or all(r > rank[c] for r in inside)

    def block(self, p, q, low=False):
        if min(p, q) == 0:
            block = SINGLE
        elif min(p, q) == 1:
            n = max(p, q)
            start = 1 if low else self.base
            slopes = list(range(start, start+n))
            if p == 1:
                slopes.reverse()
            # The first gap dominates the entire suffix, at each split.
            stretch = n+1 if low else 1
            gaps = [8**j for j in reversed(range(n))]
            pts = tuple((stretch*x, y) for x, y in locations(gaps, slopes))
            if self.check:
                for i, j in combinations(range(n+1), 2):
                    x, y = pts[i]
                    u, v = pts[j]
                    assert 7*abs((v-y)*stretch-slopes[i]*(u-x)) < u-x
                    if low:
                        assert 0 < v-y < u-x
                    else:
                        assert v-y >= self.base*(u-x)
            block = Block(pts, (0,)*(n+1))
            self.pairs += comb(n+1, 2)
        else:
            t = self.fresh()
            children = [self.block(p-u, q-d) for u, d in COST]
            block = self.join(t, children, SIX)
        assert len(block.points) == comb(p+q, p)
        return block

    def layers(self, m):
        children = [self.block(i, m-i, low=(i == 1 and m >= 4)) for i in range(m+1)]
        slopes = [self.base+m+4*i for i in range(1, m+1)]
        centers = list(locations([8**i for i in range(m)], slopes))
        whole, groups = combine(centers, children, 1)
        if self.check:
            for j in range(1, m+1):
                for i in range(j):
                    for (x, y), (u, v) in product(groups[i], groups[j]):
                        assert abs(v-y-slopes[j-1]*(u-x)) < u-x
                        self.pairs += 1
            assert self.pairs == comb(1 << m, 2)
            if m >= 4:
                for j in (1, m-1):
                    assert len(groups[j]) >= 3
                    for (x, y), (u, v) in combinations(groups[j], 2):
                        if j == 1:
                            assert v-y < u-x
                        else:
                            assert v-y >= self.base*(u-x)
        assert len(whole.points) == 1 << m
        assert self.used == self.total == charges(m)
        assert max(whole.depth) == max(1, m//2)
        return whole

    def spine(self, height):
        if height == 0:
            return SINGLE
        t = self.fresh()
        return self.join(t, [self.spine(height-1)]+[SINGLE]*4, FIVE)

def facts(block):
    n = len(block.points)
    seq = edges(block.points)
    rev = [[(j, i) for i, j in g] for g in seq]
    return length(n, seq), length(n, rev), polygon(n, seq)


def test(deep=False):
    check_template()
    for m in range(1, 11):
        builder = Builder(charges(m))
        b = builder.layers(m)
        brute = facts(b) if m <= 7 or deep else None
        if brute:
            assert brute == (m, m, m+1), (m, brute)
        print(m, len(b.points), builder.used+1, max(b.depth), builder.pairs, brute)
    for r in range(1, 16):
        c = Builder(r)
        b = c.spine(r)
        assert c.used == r and b.depth[0] == r and len(b.points) == 4*r+1
        assert c.pairs == comb(4*r+1, 2)
        facts(b)
    print("checked 15 five-child spines")
    for m in range(801):
        charges(m)
    print("checked direction counts up to m=800")


def main():
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("m", nargs="?", type=int, help="construct 2^m points")
    ap.add_argument("--comb", type=int, help="construct a five-child spine of this height")
    ap.add_argument("--csv", type=Path, help="write x, y and compulsory path length")
    ap.add_argument("--test", action="store_true")
    ap.add_argument("--deep", action="store_true", help="with --test, compute exact polygons through 1024 points")
    ap.add_argument("--fast", action="store_true", help="skip the quadratic pair checks")
    a = ap.parse_args()
    if a.test:
        test(a.deep)
        return
    if (a.m is None) == (a.comb is None) or (a.m or a.comb or 0) < 1:
        ap.error("specify a positive m or a positive --comb height")
    if a.comb is not None:
        builder = Builder(a.comb, not a.fast)
        b = builder.spine(a.comb)
    else:
        builder = Builder(charges(a.m), not a.fast)
        b = builder.layers(a.m)
    print("points", len(b.points), "required directions", builder.used+int(a.m is not None),
          "required along one path", max(b.depth))
    if len(b.points) <= 128 and not a.fast:
        print("cup edges, cap edges, largest convex subset", facts(b))
    if a.csv:
        with a.csv.open("w", newline="", encoding="utf-8") as fp:
            out = writer(fp)
            out.writerow(("x", "y", "path_lower_bound"))
            out.writerows((x, y, h) for (x, y), h in zip(b.points, b.depth, strict=True))


if __name__ == "__main__":
    main()

