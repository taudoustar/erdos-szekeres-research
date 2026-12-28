"""Check the bounded-drift compression in 多次压缩与固定帽长.md.

No third-party modules. Use Python 3.10+, with assertions enabled.
"""
from argparse import ArgumentParser
from collections import Counter
from itertools import combinations, combinations_with_replacement, product
from math import comb, isqrt
from random import Random


def drift(m, d, q, H):
    assert 1 <= q < m and d >= 2 and H >= 1
    B = (m-1)//H
    return (max(1, d-2)*(H-1) + 2*q-1 + ((d-1)*q*q+2*q-1)*B)


def estimate(m, d, q=None, H=None, g=None):
    """Return (conjectured maximum, elementary bound, bound (7), D, E)."""
    if q is None:
        q = d-2
    if not 1 <= q <= d-2 or m < q+2:
        raise ValueError("need d>=3, 1<=q<=d-2, m>=q+2")
    if g is None:
        g = isqrt(m-1)+1
    if H is None:
        H = q*g
    if min(H, g) < 1:
        raise ValueError("H and g must be positive")
    D = drift(m, d, q, H)
    R = comb(m+d-3, d-2)
    E = q*R*((d-1)*D+(3*d-5)*g+2*q+d-2+2*(d-2)*((m+g-1)//g))
    target = sum(comb(m+d-q-3, j) for j in range(d-q-1, d+1))
    return target, comb(m+d-1, d), comb(m-q+d-1, d)+E, D, E


def omit(x, i):
    return x[:i]+x[i+1:]


def solve(t, C, m, q, H, stats):
    """Compute scores on a finite ordered labelling. Colour indices start at 0."""
    n, d = len(t), len(t[0])
    D = drift(m, d, q, H)
    B = (m-1)//H
    I = {s: range(max(s-q, 1), s+1) for s in range(1, m+1)}
    special = {s for s, J in I.items() if (J[0]-1)//H != (s-1)//H}
    flat = {a for s in special for a in I[s] if a != I[s][0]}
    psi = [0]
    for a in range(1, m+1):
        psi.append(psi[-1]+int(a not in flat))
    assert len(special) <= q*B and m-psi[m] <= (2*q-1)*B
    for s in special:
        assert len({psi[a] for a in I[s]}) == 1
    stats["cases"] += 1
    stats["vertices"] += n
    points = []
    answer = {}
    peaks = []
    for v, row in enumerate(t):
        assert row == tuple(sorted(row)) and 1 <= row[0] <= row[-1] <= m
        line = tuple(I[a] for a in row)
        sp = [i for i in range(d) if row[i] in special]
        plain = [i for i in range(d) if i not in sp]
        F = []
        for i in range(d):
            active = omit(row, i)
            S = [j for j, s in enumerate(active) if s in special]
            raw = {p: (1, ()) for p in product(*omit(line, i))}
            for u in range(v):
                if C[u, v] != i:
                    continue
                assert t[u][i] < row[i]
                for p, (score, record) in answer[u, i].items():
                    if p in raw and score+1 > raw[p][0]:
                        raw[p] = score+1, record
            if i:
                for p, best in answer[v, i-1].items():
                    if p in raw and best[0] > raw[p][0]:
                        raw[p] = best
            mass = {p: sum(psi[a] for a in p) for p in raw}
            best = {}
            for b in raw:
                val, witness = 0, ()
                for a, (score, record) in raw.items():
                    if score <= val or any(a[j] > b[j] for j in S):
                        continue
                    fee = 0 if i in sp else max(0, mass[b]-mass[a])
                    if score-fee > val:
                        val = score-fee
                        witness = record+((v, i, a, b, fee),)
                assert 1 <= val <= row[i]
                best[b] = val, witness
                stats["states"] += 1
                stats["paid"] += int(any(w[-1] for w in witness))
                if val > m-q:
                    peaks.append(witness)
            answer[v, i] = best
            F.append({p: max(score, row[i]-q) for p, (score, _) in best.items()})

        # Special coordinates by increasing iteration.
        x = tuple(J[0] for J in line)
        while True:
            nxt = tuple(F[i][omit(x, i)] if i in sp else x[i] for i in range(d))
            if nxt == x:
                break
            assert all(a <= b for a, b in zip(x, nxt))
            x = nxt
        # Independently tabulate f_i(s), checking that it is well-defined.
        fs = {}
        for i in plain:
            f = {}
            for p, val in F[i].items():
                if any(p[j-int(j > i)] != x[j] for j in sp):
                    continue
                s = sum(psi[p[j-int(j > i)]] for j in plain if j != i)
                assert f.setdefault(s, val) == val
            for s in sorted(f)[1:]:
                assert 0 <= f[s-1]-f[s] <= 1
            fs[i] = {s: psi[val] for s, val in f.items()}
        # Improve one ordinary coordinate by a unit until the potential stops.
        y = {i: psi[x[i]] for i in plain}
        seen = set()
        while True:
            key = tuple(y.values())
            assert key not in seen
            seen.add(key)
            for i in plain:
                goal = fs[i][sum(y.values())-y[i]]
                if y[i] != goal:
                    y[i] += 1 if y[i] < goal else -1
                    break
            else:
                break
        x = tuple(next(a for a in line[i] if psi[a] == y[i]) if i in plain
                  else x[i] for i in range(d))
        x = tuple(F[i][omit(x, i)] for i in range(d))

        def valid(a):
            return all(F[i][omit(a, i)] == a[i] for i in range(d))
        assert valid(x)
        while x != tuple(sorted(x)):
            i = next(i for i in range(d-1) if x[i] > x[i+1])
            assert i in plain and i+1 in plain
            x = x[:i]+(x[i+1], x[i])+x[i+2:]
            assert valid(x)
            stats["swaps"] += 1
        assert all(a in J for a, J in zip(x, line))
        points.append(x)
    assert len(set(points)) == n
    if n > comb(m-q+d-1, d):
        stats["over"] += 1
        assert peaks
    if not peaks:
        assert all(x[-1] <= m-q for x in points)
    # Recover actual labelled chains and check endpoints and score.
    for walk in peaks:
        stats["high"] += 1
        cost = sum(w[-1] for w in walk)
        ids = [walk[0][0]]
        for a, b in zip(walk, walk[1:]):
            assert a[3] == b[2]
            if a[0] != b[0]:
                assert a[0] < b[0] and C[a[0], b[0]] == a[1] == b[1]
                ids.append(b[0])
            else:
                assert b[1] == a[1]+1
        assert len(ids)-cost >= m-q+1 and cost < q
        L, R = t[ids[0]], t[ids[-1]]
        assert L[0] <= q and R[-1] >= m-q+1
        assert all(abs(a-b) <= D for a, b in zip(L[1:], R[:-1])), (d, q, m, H, L, R, D)
        assert all((a-1)//H <= (b-1)//H for a, b in zip(walk[0][2], walk[-1][3]))
    return points


def bridge(T, U, L, R):
    """Check the splice conclusion for a pair of ordered caps."""
    def cap(path):
        return all(not T[a, b, c] for a, b, c in zip(path, path[1:], path[2:]))
    assert cap(L) and cap(R) and L[-1] < R[0] and len(L) == len(R)
    assert all(U[a, b] >= U[c, d] for a, b, c, d in zip(L, L[1:], R, R[1:]))
    return next(i for i in range(len(L)) if cap(L[:i+1]+R[i:]))


def test():
    from chord_cover import turns, rank
    rng = Random(271227)
    stats = Counter()
    for d in range(2, 6):
        for q in range(1, min(3, d)+1):
            for _ in range(36):
                m = rng.randint(q+1, 9)
                H = rng.randint(1, m+1)
                pool = list(combinations_with_replacement(range(1, m+1), d))
                sample = rng.sample(pool, rng.randint(1, min(len(pool), 52)))
                weights = [rng.random() for i in range(d)]
                t = sorted(sample, key=lambda x: sum(a*w for a, w in zip(x, weights)))
                C = {(u, v): rng.choice([i for i in range(d) if t[u][i] < t[v][i]])
                     for u, v in combinations(range(len(t)), 2)}
                solve(t, C, m, q, H, stats)
    # Long two-colour examples at a scale where the distance bound is nontrivial.
    for q in (1, 2, 3):
        m, H = 300, 23*q
        t = [(r, m) for r in range(1, m+1)]
        solve(t, {(u, v): 0 for u, v in combinations(range(m), 2)}, m, q, H, stats)
    print(dict(sorted(stats.items())))
    b = eq = 0
    for _ in range(240):
        n = 12
        T = turns([(i, rng.randrange(10**12)) for i in range(n)])
        U = rank(T, n, True)
        for h in (2, 3, 4):
            for both in combinations(range(n), 2*h):
                L, R = both[:h], both[h:]
                if any(T[x, y, z] for P in (L, R) for x, y, z in zip(P, P[1:], P[2:])):
                    continue
                diff = [U[i, j]-U[a, c] for i, j, a, c in zip(L, L[1:], R, R[1:])]
                if min(diff) >= 0:
                    bridge(T, U, L, R)
                    b += 1
                    eq += int(min(diff) == 0)
    print("cap pairs", b, "including equality", eq)


def main():
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("--test", action="store_true")
    ap.add_argument("--m", type=int)
    ap.add_argument("--d", type=int, default=4)
    ap.add_argument("--q", type=int)
    args = ap.parse_args()
    if args.test:
        test()
    elif args.m is not None:
        print("target, classical, bound (7), D, E")
        print(*estimate(args.m, args.d, args.q))
    else:
        print("d  m   D   savings in units of C(m,d-1)")
        for d in (4, 5, 6, 10):
            for m in (10**6, 10**8, 10**10, 10**12):
                target, old, new, D, E = estimate(m, d)
                assert target <= new and target <= old
                print(d, m, D, round((old-new)/comb(m, d-1), 5))


if __name__ == "__main__":
    main()

