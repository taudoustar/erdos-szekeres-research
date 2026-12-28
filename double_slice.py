"""检查无五点帽时的相邻切片和两个整数上界。Python 3.10+，仅用标准库。

python -B double_slice.py
python -B double_slice.py --example 9
python -B double_slice.py --points chord8.csv
python -B double_slice.py --test
"""
from argparse import ArgumentParser
from csv import reader
from itertools import combinations, permutations
from math import comb
from random import Random

from chord_cover import chains, five, rank, turns


def estimate(k):
    if k < 4:
        raise ValueError("k must be at least 4")
    n = (k - 1).bit_length()
    raw = (k * (k + 1) + (k - 1) ** 2 // 4
           + (k - 1) * (comb(k - 1, 2) + 1) + 12 * k * (n + 4))
    assert raw // 3 == comb(k, 3) + k + k * k // 4 - 1 + 4 * k * (n + 4)
    return raw // 3


def reaches(T, C, n, starts):
    """Bit b means a b-point cup. Endpoints at a singleton are allowed."""
    edge = {}
    last = []
    for j in range(n):
        a = [2 if j in starts else 0] * 3
        for i in range(j):
            z = 2 if i in starts else 0
            for h in range(i):
                if T[h, i, j]:
                    z |= edge[h, i]
            edge[i, j] = z << 1
            for c in range(C[i, j], 3):
                a[c] |= edge[i, j]
        last.append(a)
    return last


def holes(k, t):
    """Return the four sets of endpoints with no two required witnesses."""
    def one_face(rows, d):
        M = {(a, b) for i, a, b in rows if i == d}
        return {x for x, (i, a, b) in enumerate(rows) if i == d
                and not any(q == a and b < high < k and
                            any((c, high) in M for c in range(a + 1, b - 1))
                            for q, high in M)}
    rev = [tuple(k + 1 - i for i in reversed(row)) for row in t]
    return [one_face(R, d) for R in (t, rev) for d in (1, 2)]


def check(T, n, given_k=None, verbose=False):
    cups, caps = chains(T, n, True), chains(T, n, False)
    if max(caps.values()) > 3:
        raise ValueError("a 5-cap exists")
    k0 = max(cups[e] + caps[e] for e in cups)
    k = max(k0, 4) if given_k is None else given_k
    if k < max(k0, 4):
        raise ValueError("k is too small")
    U = rank(T, n, True)
    C = {e: 3 - v for e, v in rank(T, n, False).items()}  # 0, 1, 2
    t = [tuple(1 + max((U[i, j] for i in range(j) if C[i, j] <= h), default=0)
               for h in range(3)) for j in range(n)]
    assert len(set(t)) == n and max(row[-1] for row in t) <= k
    for (x, y), c in C.items():
        assert t[x][c] <= U[x, y] < t[y][c]
    bad = holes(k, t)
    assert max(map(len, bad)) <= k * ((k - 1).bit_length() + 4)
    K = sorted(set(range(n)).difference(*bad))
    for x, y in combinations(K, 2):
        d, A, L = t[x]
        a, b, e = t[y]
        if cups[x, y] == k - 1:
            assert d == 1 and e == k and L + 2 <= a
        if cups[x, y] >= k - 2 and d <= 2 and e >= k - 1:
            assert not (-2 <= a - A <= 1 and -2 <= b - L <= 1)
    p = (k - 2) // 2
    starts = {x for x in K if t[x][0] == 1 and t[x][2] > p}
    paths = reaches(T, C, n, starts)
    z = {x: tuple((paths[x][i] >> s) & 1 for i, s in enumerate(t[x])) for x in K}
    keys = {x: tuple(s - 1 + z[x][i] for i, s in enumerate(t[x])) for x in K}
    slices = [dict() for r in range(k + 1)]
    loss = 0
    for x in K:
        assert tuple(sorted(keys[x])) == keys[x]
        loss += 3 - len(set(keys[x]))
        for r in set(keys[x]):
            choices = [i for i, s in enumerate(t[x]) if keys[x][i] == r and
                       ((z[x][i] and s not in t[x][i+1:]) or
                        (not z[x][i] and s not in t[x][:i]))]
            assert choices
            slices[r][x] = choices
    assert loss <= k * (k + 1)
    assert all(t[x][0] == 1 and t[x][2] <= p for x in slices[0])
    assert all(t[x][2] == k and t[x][0] >= p + 3 for x in slices[k])
    assert len(slices[0]) + len(slices[k]) <= (k - 1) ** 2 // 4
    both = 0
    for r in range(1, k):
        live = slices[r]
        if not live:
            continue
        assert len(live) <= comb(k - 1, 2) + 1
        path = reaches(T, C, n, live)
        cells = {}
        for x, opts in live.items():
            both += len(opts) - 1
            for i in opts:
                pos = tuple(j for j in range(3) if i != j)
                a = tuple(t[x][j] for j in pos)
                v = tuple(t[x][j] - 1 + ((path[x][j] >> t[x][j]) & 1) for j in pos)
                assert 1 <= v[0] <= v[1] <= k - 1
                cells[x, i] = (pos, a, v)
        for x, y in combinations(live, 2):
            c = C[x, y]
            assert cups[x, y] < k - 1
            for i in live[x]:
                for h in live[y]:
                    px, a, v = cells[x, i]
                    py, b, w = cells[y, h]
                    assert any(px[j] <= c <= py[j] and a[j] < b[j] and v[j] < w[j]
                               for j in range(2))
                    if cups[x, y] >= k - 2 and v[0] == 1 and w[1] == k - 1:
                        assert v[1] - w[0] not in (0, 1)
    sizes = list(map(len, slices))
    assert 3 * len(K) == sum(sizes) + loss
    assert n <= estimate(k)
    if verbose:
        print("k", k, "points", n, "four exception counts", list(map(len, bad)))
        print("kept", len(K), "sizes (including both ends)", sizes, "loss", loss)
        print("two valid deletions", both, "bound from actual exceptions",
              estimate(k) - 4 * k * ((k - 1).bit_length() + 4) + n - len(K))
    return 1, n, len(K), sum(sizes[1:-1]), loss, both


def example(k, verbose=False):
    from rooted_paths import example as rooted
    from ray_groups import project
    from convex_check import turn
    P = rooted(k, 4)
    Q, H = project(P, P[0])
    n = len(H)
    assert n == comb(k, 3) + k
    T = {(i, j, h): turn(H[i], H[j], H[h]) < 0
         for i, j, h in combinations(range(n), 3)}
    if k <= 7:
        assert T == turns([(x, -y) for x, y in Q])
    return check(T, n, k, verbose)


def test():
    for k in range(4, 100001):
        estimate(k)
    sample = [example(k) for k in range(5, 11)]
    for n in range(3, 8):
        for ys in permutations(range(n)):
            try:
                T = turns(list(enumerate(ys)))
            except ValueError:
                continue
            if max(chains(T, n, False).values()) <= 3:
                sample.append(check(T, n))
    rng = Random(271228)
    for n in range(7, 17):
        for _ in range(400):
            points = [(x, rng.randrange(-100000, 100000) + 10000*x*x) for x in range(n)]
            try:
                T = turns(points)
            except ValueError:
                continue
            if max(chains(T, n, False).values()) <= 3:
                sample.append(check(T, n))
    print("cases, points, kept, slice entries, losses, double choices")
    print(*map(sum, zip(*sample)))


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--test", action="store_true")
    parser.add_argument("--points")
    parser.add_argument("--example", type=int)
    args = parser.parse_args()
    if args.test:
        test()
    elif args.points:
        with open(args.points, encoding="utf-8-sig", newline="") as f:
            points = sorted((int(x), int(y)) for row in reader(f) if row
                            for x, y in [row] if x.strip().lower() != "x")
        if len(points) < 3:
            raise ValueError("need at least three points")
        check(turns(points), len(points), verbose=True)
    elif args.example is not None:
        example(args.example, True)
    else:
        print("k   target   old   new   cup_cap")
        for k in (10, 50, 100, 200, 500, 1000, 10000):
            print(k, comb(k, 3) + k, five(k), estimate(k), comb(k + 2, 3))


if __name__ == "__main__":
    main()

