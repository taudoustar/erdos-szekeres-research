"""Independent checks for 一列两侧的容量.md. Python 3.10+ with assertions."""
from bisect import bisect_left
from collections import Counter
from fractions import Fraction as Q
from random import Random

from circle_cap import data
from common_side import columns, down, up, unpack
from first_full import band, bits, measure

TABLE = [0, 1, 4, 7, 1, 3, 7, 10, 1, 4, 8, 13, 1, 5, 10, 15]


def threshold(t):
    return 1+t//(4 if t < 20 else 5)


def extra(t, u):
    m = Q(t+1, 2)
    length = Q(3*t+5, 4)
    return (m*m-length*length/12-Q(5, 4)-max(Q(0), u-Q(t-1, 8))**2/2
            -(u-1)*t-1)


def arithmetic(stats):
    for t in range(4, 121):
        u = threshold(t)
        B = [band(y, t) for y in range(t+2)]
        target = (u-1)*t+1
        best = table_best = t**3
        # For d >= t*t the left hand side of (5) is at least t*t.
        for d in range(t*t+1):
            total = d
            for k in range(2, t+1):
                cost = B[t+1]-d-B[t+1-k]
                y = bisect_left(B, cost, k)
                assert k <= y <= t+1 and B[y] >= cost
                total += max(0, y-u)-max(0, k-u)
            best = min(best, total-target)
            if d < target:
                table_best = min(table_best, total-target)
            stats["integer cases"] += 1
        if t < 20:
            assert table_best == TABLE[t-4] and best >= 0
        else:
            assert extra(t, u) > 0 and best >= extra(t, u)
            assert extra(t, Q(t, 5)+1) == Q(3*t*t+2490*t-26525, 9600)
    # Verify the weights of the interpolated sum using exact rational areas.
    for t in range(20, 401):
        u = threshold(t)
        m, length = Q(t+1, 2), Q(3*t+5, 4)
        start, end = m-length/2, m+length/2
        assert start >= 2 and end <= t-1
        weights = [Q(0)]*(t+1)
        for k in range(2, t-1):
            a, b = max(k, start), min(k+1, end)
            if a >= b:
                continue
            inc = Q((b-k)**2-(a-k)**2, 2)
            weights[k] += b-a-inc
            weights[k+1] += inc
        assert weights[1:] == weights[:0:-1]
        assert sum(weights) == length and min(weights) >= 0 and max(weights) <= 1
        gain = sum(c*(k*(t+1-k)-1) for k, c in enumerate(weights))/length
        loss = sum(c*max(u-k, 0) for k, c in enumerate(weights))
        assert gain-loss-(u-1)*t-1 >= extra(t, u)
        stats["integrals"] += 1


def inspect(w, sizes, t, h, stats):
    # h has actual angle zero. S is the half with positive entries of w.
    assert w[0] == h+1 and sizes[h] > 0
    s = list(map(abs, sizes))
    F = data(w, sizes)
    M, p, G, rank = measure(s, F)
    z = [max(0, y+1-t) for y in p]
    v = [x-y for x, y in zip(s, z)]
    u = threshold(t)
    if min(v) < 1 or v[h] != t or any(not (F[i] >> h & 1) for i in range(h)):
        return
    if max(z[:h]) > u:
        return
    q, S = M-s[h], F[h]
    r = rank(S)
    D = sum(v[i] for i in bits(S))
    assert D <= band(r, t) and sum(v[:h])+D <= q*t
    assert sum(v) <= band(M, t)
    stats["words"] += 1
    stats["at threshold"] += max(z[:h]) == u
    ang = {abs(a)-1: j for j, a in enumerate(w)}
    relevant = [i for i in range(len(w)) if i < h or (1 << i) & S]
    ids = {i: j+1 for j, i in enumerate(relevant)}
    arc = [(1 if a > 0 else -1)*ids[abs(a)-1] for a in w if abs(a)-1 in ids]
    all_units, index = unpack(arc, [s[i] for i in relevant],
                              [sizes[i]*w[ang[i]] < 0 for i in relevant])
    owner = {a: relevant[i] for a, i in index.items()}
    assert up(all_units) <= q
    tail = {a for a in all_units if owner[a] > h}
    use_tail = down(a for a in all_units if a in tail) <= t
    kept = tail.copy() if use_tail else set()
    for i in reversed(range(h)):
        opposite = [a for a in all_units if a in kept and (G[i] >> owner[a] & 1)]
        groups = columns(opposite, stats)
        if len(groups) == t:
            assert len(groups[-1]) <= z[i]
            kept.difference_update(groups[-1])
            stats["deletions"] += 1
        kept.update(a for a in all_units if owner[a] == i)
        assert down(a for a in all_units if a in kept) <= t
    if use_tail:
        assert sum(v[:h])+D <= len(kept) <= q*t
        stats["short far chains"] += 1
        return
    assert r >= t+1
    stats["long far chains"] += 1
    mass = Counter(owner[a] for a in kept)
    b = len(mass)
    length = [mass[i]+int(mass[i] > 0) for i in range(h)]
    labels, row = unpack([a for a in w if abs(a) <= h], length, [True]*h)
    assert len(labels) >= sum(v[:h])+b
    groups = [[] for _ in range(q+1)]
    depth = [0]*len(labels)
    for k in reversed(range(len(labels))):
        depth[k] = 1+max((depth[j] for j in range(k+1, len(labels))
                          if labels[j] > labels[k]), default=0)
        groups[depth[k]-1].append(row[labels[k]])
    booked = gain = 0
    for j, group in enumerate(groups, 1):
        l = max(0, q-j)
        k = r-l
        if k == 1:
            assert len(group) <= b
            continue
        booked += len(group)
        assert len(group) <= t
        if not 2 <= k <= t:
            continue
        y = t+1
        if group:
            right = max(ang[i] for i in group)
            A = sum(1 << i for i in bits(S) if ang[i] < right)
            y = rank(S ^ A)
            assert rank(A) <= l and y >= k and y+len(group) <= t+u
            assert D <= band(l, t)+band(y, t)
            y = min(y, t+1)
        assert band(y, t)+band(t+1-k, t)+band(r, t)-D >= band(t+1, t)
        gain += t-len(group)-max(0, k-u)
    assert booked >= sum(v[:h]) and booked+D <= q*t
    assert gain+band(r, t)-D >= (u-1)*t+1
    if t >= 20:
        assert q*t-booked-D >= extra(t, u)


def main():
    stats = Counter()
    rng = Random(192718)
    for t in range(4, 36):
        u = threshold(t)
        for r in range(t+1, t+u):
            w = (2, 1, *range(3, 3+r))
            sizes = (-t-u, t+u+1, *range(-r, 0))
            inspect(w, sizes, t, 1, stats)
    for _ in range(18000):
        t = rng.randrange(4, 14)
        h = rng.randint(1, 6)
        n = h+1+rng.randint(1, 10)
        signs = [rng.choice((-1, 1)) if i < h else 1 for i in range(n)]
        w = (h+1, *(signs[i]*(i+1) for i in rng.sample(
            [j for j in range(n) if j != h], n-1)))
        sizes = [-signs[i]*rng.randint(1, t+threshold(t)) if i < h
                 else rng.choice((-1, 1))*rng.randint(1, 5) for i in range(n)]
        sizes[h] = t+threshold(t)+1
        inspect(w, sizes, t, h, stats)
    print("geometry", dict(sorted(stats.items())), flush=True)
    numbers = Counter()
    arithmetic(numbers)
    print("arithmetic", dict(numbers))


if __name__ == "__main__":
    main()
