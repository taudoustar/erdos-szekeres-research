"""Assign different hull triangles to points with three positive runs.

Run without arguments for the exact tests, or use
    python -B hull_triangles.py points32.csv
to print one assignment in 1-based input indices.
"""
from argparse import ArgumentParser
from collections import defaultdict
from csv import reader
from itertools import combinations
from math import comb
from random import Random

from convex_check import hull, lower_example, max_convex, turn
from cyclic_labels import lengths
from ray_groups import project, ray_groups


def contains(triangle, p):
    a, b, c = triangle
    signs = [turn(x, y, p) for x, y in ((a, b), (b, c), (c, a))]
    return min(signs) > 0 or max(signs) < 0


def assign(points, origin=None, largest_fixed_point=False):
    """Return a dict mapping each three-run point to a containing triangle."""
    P = list(points)
    H = hull(P)
    k = len(H)
    if k < 3 or len(set(P)) != len(P):
        raise ValueError("Need at least three noncollinear, distinct points.")
    if len(max_convex(P)) != k:
        raise ValueError("The convex hull is not a maximum convex subset.")
    o = H[0] if origin is None else origin
    Q, X = project(P, o)
    m = k-1
    # The hull labels are 1,...,m, with 0 reserved for the origin.
    h = [-1] + sorted(X.index(p) for p in H if p != o)
    U, _, _ = lengths(Q)
    assert all(U[h[a]][h[b]] == b-a for a, b in combinations(range(1, k), 2))
    I, J, cols = {}, {}, defaultdict(list)
    for p, point in enumerate(X):
        if ray_groups(P, point) != 3:
            continue
        pairs = [(i, j) for i in range(p) for j in range(p+1, len(X))
                 if turn(Q[i], Q[p], Q[j]) < 0]
        I[p] = {i for i, j in pairs}
        J[p] = {j for i, j in pairs}
        assert pairs and len(I[p])*len(J[p]) == len(pairs)
        e = sum(v < p for v in h[1:])
        a = e if largest_fixed_point else 1
        for _ in range(e):
            b = a + U[h[a]][p]
            assert e < b <= m
            new_a = b - U[p][h[b]]
            assert 1 <= new_a <= e
            if new_a == a:
                break
            assert (new_a < a) == largest_fixed_point
            a = new_a
        else:
            raise AssertionError("Fixed point not reached")
        assert U[h[a]][p] == U[p][h[b]] == b-a
        assert h[a] in I[p] and h[b] in J[p]
        cols[a, b].append(p)

    used, result = set(), {}
    for (a, b), S in sorted(cols.items()):
        for p, q in combinations(S, 2):
            assert p in I[q] and q in J[p]
            assert I[p] <= I[q] and J[q] <= J[p]
        for c in range(b+1, k):
            if cols.get((b, c)):
                q = cols[b, c][0]
                assert q in J[S[-1]] or S[-1] in I[q]
        left, right = [], []
        z = 2*k
        for i, p in enumerate(S):
            prev = [u for u in range(1, a)
                    if h[u] in I[p] or (cols.get((u, a)) and cols[u, a][-1] in I[p])]
            after = [v for v in range(b+1, k)
                     if h[v] in J[p] or (cols.get((b, v)) and cols[b, v][0] in J[p])]
            left.append(min([a] + prev))
            right.append(max([b] + after))
            if i:
                assert left[-1] <= left[-2] and right[-1] <= right[-2]
            for s in range(i+1):
                assert i-s+1 <= k-1-(right[i]-left[s])
            z = min(z-1, k+left[i]-1)
            assert right[i] < z <= k+left[i]-1
            w = z % k
            triangle = X[h[a]], X[h[b]], o if w == 0 else X[h[w]]
            key = tuple(sorted(triangle))
            assert len(set(triangle)) == 3 and key not in used
            assert contains(triangle, X[p])
            used.add(key)
            result[X[p]] = triangle

    assert set(result) == {p for p in P if ray_groups(P, p) == 3}
    assert len(used) == len(result) <= comb(k, 3)
    return result


def test():
    count = 0
    for k in range(3, 9):
        P = lower_example(k+1)
        # Also test sets with the higher-run points removed.
        T = [p for p in P if ray_groups(P, p) <= 3]
        for S in (P, T):
            H = hull(S)
            for o in H if k <= 6 else H[:1]:
                for reverse in (False, True):
                    assert len(assign(S, o, reverse)) == comb(k, 3)
                    count += 1
        print(f"k={k}  all {comb(k, 3)} hull triangles used")
    rng = Random(4961023)
    trials, checked, choices, anchors = 0, 0, 0, 0
    while checked < 300:
        trials += 1
        P = []
        while len(P) < 5 + checked % 9:
            q = rng.randrange(200), rng.randrange(200)
            if q not in P and all(turn(a, b, q) for a, b in combinations(P, 2)):
                P.append(q)
        H = hull(P)
        if len(max_convex(P)) != len(H):
            continue
        checked += 1
        for o in H:
            A = assign(P, o)
            B = assign(P, o, True)
            choices += (A != B)
            anchors += 1
    print(f"{count} runs on extremal examples; {checked} random sets out of {trials} draws")
    print(f"{anchors} anchor choices, {choices} with different assignments")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("csv", nargs="?")
    args = parser.parse_args()
    if not args.csv:
        test()
    else:
        with open(args.csv, encoding="utf-8-sig", newline="") as f:
            rows = list(reader(f))
        if rows and [col.strip().lower() for col in rows[0]] == ["x", "y"]:
            rows = rows[1:]
        points = [(int(x), int(y)) for x, y in rows]
        idx = {p: i+1 for i, p in enumerate(points)}
        ans = assign(points)
        print("p,a,b,c")
        for p, triangle in sorted(ans.items(), key=lambda item: idx[item[0]]):
            print(idx[p], *(idx[q] for q in triangle), sep=",")

