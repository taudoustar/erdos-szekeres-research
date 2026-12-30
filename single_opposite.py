"""Check the construction and the inequalities in 反向块与满长近链.md.

Use signed angular order as in circle_blocks.py. The anchor is first in
angular order and points in the positive direction. Python 3.10+.
"""
from collections import Counter
from functools import lru_cache
from itertools import permutations, product
from random import Random

from arc_splice import band
from circle_cap import data
from common_side import columns, down, rank, unpack, up
from reorient import down_starts, reorient


def inspect(w, signed, h, y, t, stats, extra=0):
    assert w[0] == h+1 and 0 <= y < h and signed[h] > 0
    n = len(w)
    sizes = list(map(abs, signed))
    pref = data(w, signed)
    near = [False]*n
    for j in w:
        near[abs(j)-1] = j*signed[abs(j)-1] < 0
    assert all(near[i] == (i != y) for i in range(h))

    @lru_cache(None)
    def rho(mask):
        if not mask:
            return 0
        i = (mask & -mask).bit_length()-1
        rest = mask ^ (1 << i)
        u = rest & pref[i]
        return max(rho(rest), sizes[i]+bool(u)+rho(u), 1+rho(rest ^ u))

    def mask(indices):
        return sum(1 << i for i in indices)

    def other(i):
        return ((1 << n)-(2 << i)) ^ pref[i]

    sizes[h] = x = max(t, sizes[h], 1+rho(other(h)))
    p = []
    for i in reversed(range(n)):
        if i == y:
            # Perturb the vertical length to guarantee a positive contribution.
            sizes[y] = max(sizes[y], rho(other(y))+2-t)
        p.append(max(sizes[i]-1, rho(other(i))))
    p.reverse()
    val = [max(0, a-max(0, b+1-t)) for a, b in zip(sizes, p)]
    M = max(max(p)+1, max(sizes[i]+rho(pref[i]) for i in range(n)))+extra
    q = M-x
    H = [i for i in range(h) if val[i]]
    X = [i for i in H if i != y]
    S = [i for i in range(h+1, n) if val[i] and pref[h] >> i & 1]
    J = H+S
    r, v, s = p[y]-x, val[y], sizes[y]
    assert q >= 1 and r >= 0 and x >= t and s+t == x+r+v+1
    g = rho(mask(J) & pref[y])
    u = min(v, max(0, t-g))
    Q = [i for i in X if sizes[i] == q]
    B = [i for i in Q if i < y]
    A = [i for i in Q if i > y]
    E = [i for i in X if i < y and sizes[i] == q-1 and pref[i] >> y & 1]
    a, b, e = len(A), len(B), len(E)
    for i in X:
        assert sizes[i] <= q
        if sizes[i] >= q-1:
            assert not pref[i] & mask(X+S)
    for z in Q:
        assert not (mask(J) & pref[z])
        assert all(not (pref[i] >> z & 1) for i in X)
        assert (z < y or pref[y] >> z & 1)
    if b and g:
        assert b+s+g <= p[B[0]] <= q+t-2
    if e and b:
        assert not other(y) & mask(J)

    # Construct and separately verify the unit rows.
    initial, owner = unpack(w, sizes, near)
    chunks = {i: [z for z in initial if owner[z] == i] for i in H}
    order = [j-1 for j in w if j-1 in S]
    assert len(order) == len(S)
    parts = reorient([(i, signed[i]) for i in order], t)
    offset = sum(sizes)
    for i, part in zip(order, parts):
        assert len(part) >= val[i]
        chunks[i] = [-offset-z for z in part[:val[i]]]
        owner.update((z, i) for z in chunks[i])
    window = [z for j in w for z in chunks.get(abs(j)-1, [])]
    tail = [z for z in window if owner[z] in S]
    c = int(up(tail) == q)
    assert up(tail) <= q
    if c:
        out = [z for z in tail if pref[y] >> owner[z] & 1]
        inside = [z for z in tail if z not in out]
        assert rank(inside) <= r and up(out) >= q-r
    if a+c:
        assert q+a+c <= g+r+1 and a+b+c+v <= t
    cost = sum(val[i] for i in X+S)

    for amount in sorted({0, u}):
        kept = set(tail)
        for i in H[::-1]:
            prev = len(kept)
            if i == y:
                arc = [z for z in window if z in kept and pref[y] >> owner[z] & 1]
                assert rank(arc) <= g
                kept.update(chunks[i][:amount])
            else:
                arc = [z for z in window if z in kept and other(i) >> owner[z] & 1]
                assert rank(arc) <= p[i]
                group = columns(arc, stats)
                if len(group) == t:
                    assert len(group[-1]) <= p[i]+1-t
                    kept.difference_update(group[-1])
                    stats["deletions"] += 1
                kept.update(chunks[i])
                assert len(kept) >= prev+val[i]
            assert down([z for z in window if z in kept]) <= t
        units = [z for z in window if z in kept]
        depths = down_starts(units)
        rows = [[z for z, d in zip(units, depths) if d == j]
                for j in range(1, t+1)]
        assert all(row == sorted(row) and len(row) <= q for row in rows)
        pure, mixed, vertical = 0, 0, 0
        for row in rows:
            if len(row) < q:
                continue
            ids = set(owner[z] for z in row)
            if ids <= set(S):
                pure += 1
            elif y in ids:
                if v+g > t:
                    assert len(ids) == 2 and (ids-{y}).pop() in E
                mixed += 1
            else:
                assert len(ids) == 1 and next(iter(ids)) in Q
                vertical += 1
        stats["full tail"] += pure
        stats["full horizontal"] += vertical
        stats["mixed"] += mixed
        assert pure <= c and vertical <= b+a
        assert cost+amount <= len(kept) == sum(map(len, rows)) <= q*t
        if amount == 0 or v+g > t:
            assert cost+amount+t <= q*t+b+a+c+min(amount, e)
        stats["layouts"] += 1
    if b+v > t and v+g > t:
        assert a+c == 0
        for i in E:
            k = sum(j < i for j in B)
            if k:
                assert k+3 <= b and v+3 <= t and k+q+s <= 1+p[B[0]]
            assert i < B[-1]
        if e:
            first = min(B+E)
            assert b+e+q <= p[first]+2
            assert b+e <= t and (first in B or b+e < t)
            assert e <= t-2 and (v == t or e <= t-3)
        stats["two cuts"] += 1
        if q+e >= x+r+3+val[B[0]]:
            stats["unresolved by lemma"] += 1
        else:
            assert cost+v <= q*t
    else:
        assert cost+v <= q*t
    if b+v > t and v+g > t and t >= 2:
        z = B[-1]
        middle = [i for i in X if z < i < y]
        amount = max(0, t-g-1)

        @lru_cache(None)
        def ordinary(m):
            if not m:
                return 0
            i = (m & -m).bit_length()-1
            rest = m ^ (1 << i)
            if i == y and not amount:
                return ordinary(rest)
            size = amount if i == y else sizes[i]
            return max(ordinary(rest), size+ordinary(rest & pref[i]),
                       1+ordinary(rest & ~pref[i]))

        excess = sum(1 for i in middle
                     if p[i] >= t-1 and ordinary(other(i) & mask(J)) == p[i])
        slack = p[z]-r-g-v
        assert slack >= x-t+2
        kept = set(tail)
        lost = 0
        for i in H[::-1]:
            if i == y:
                outer = [j for j in window if j in kept and other(y) >> owner[j] & 1]
                inside = [j for j in window if j in kept and pref[y] >> owner[j] & 1]
                assert len(set(j > 0 for j in outer)) <= 1
                assert up(outer) <= r and rank(inside) <= g
                # First layer of the outer branch.
                layers = columns(outer, stats)
                if layers:
                    kept.difference_update(layers[0])
                    assert len(layers[0]) <= r
                    stats["outer cut"] += 1
                layers = columns(inside, stats)
                if len(layers) == t:
                    assert len(layers[-1]) <= g+1-t
                    kept.difference_update(layers[-1])
                    stats["inner cut"] += 1
                kept.update(chunks[i][:amount])
                assert down([j for j in window if j in kept]) < t
                continue
            k = t-1 if z < i < y else t
            arc = [j for j in window if j in kept and other(i) >> owner[j] & 1]
            assert rank(arc) <= ordinary(other(i) & mask(J)) <= p[i]
            layers = columns(arc, stats)
            if i == z:
                assert len(layers) < t
            if len(layers) == k:
                assert len(layers[-1]) <= p[i]+1-k
                if len(layers[-1]) > max(0, p[i]+1-t):
                    assert i in middle
                    lost += 1
                kept.difference_update(layers[-1])
            kept.update(chunks[i])
            assert down([j for j in window if j in kept]) <= k
        assert lost <= excess
        units = [j for j in window if j in kept]
        assert up(units) <= q and down(units) <= t
        assert cost+v+slack-lost <= len(units) <= q*t-t+b+min(amount, e)
        stats["second construction"] += 1
        stats["eligible in middle"] += excess
        stats["actual unit losses"] += lost
        if lost <= slack+t-b-min(amount, e):
            stats["within realized fees"] += 1
        if q+e < x+r+3+val[B[0]]:
            stats["paid by size condition"] += 1
        if excess <= slack+t-b-min(amount, e):
            stats["paid by second construction"] += 1
            assert cost+v <= q*t
        elif q+e >= x+r+3+val[B[0]]:
            stats["still inconclusive"] += 1
    # Test the desired bounds even outside the sufficient conditions.
    assert cost+v <= q*t and sum(val) <= band(M, t)
    stats["earlier"] += bool(b)
    stats["later"] += bool(a)
    stats["near q-1"] += bool(e)
    stats["cases"] += 1
    return q, b, a, c, e, v, u


def main():
    if not __debug__:
        raise RuntimeError("Assertions are required")
    stats = Counter()
    for n in range(2, 5):
        for h in range(1, n):
            for y in range(h):
                for order in permutations(i for i in range(1, n+1) if i != h+1):
                    for signs in product((-1, 1), repeat=n-1):
                        w = (h+1,)+tuple(i*j for i,j in zip(order, signs))
                        orient = [1]*n
                        for j in w:
                            i = abs(j)-1
                            if i < h:
                                orient[i] = 1 if (j > 0) == (i == y) else -1
                            elif i > h:
                                orient[i] = 1 if j > 0 else -1
                        for lengths in product((1, 3), repeat=n):
                            signed = [z*l for z,l in zip(orient, lengths)]
                            for t in (1, 2, 3):
                                inspect(w, signed, h, y, t, stats)
    print("small", dict(stats))
    rng = Random(125918)
    for _ in range(5000):
        n = rng.randint(3, 13)
        h = rng.randint(1, n-1)
        y = rng.randrange(h)
        t = rng.randint(2, 9)
        order = rng.sample([i for i in range(1, n+1) if i != h+1], n-1)
        w = [h+1]+[i*rng.choice((-1, 1)) for i in order]
        signed = [rng.randint(1, 9) for i in range(n)]
        for j in w:
            i = abs(j)-1
            if i < h and (j > 0) != (i == y) or i > h and rng.randrange(2):
                signed[i] *= -1
        inspect(w, signed, h, y, t, stats, rng.randrange(5) == 0)
    print("random and small", dict(stats))
    # Ordered q-1 and q blocks before y. The single terminal after h
    # gives prescribed rank g on the preferred side of y.
    extra = Counter()
    for t in range(2, 10):
        for b in range(1, t+1):
            for v in range(t-b+1, t+1):
                for e in {0, max(0, t-b-1)}:
                    for g in {t-v+1, t-1, t+1}:
                        q = b+v+g-t+3
                        y = b+e
                        h = y+1
                        w = ([h+1]+list(range(1, e+1))+[-y-1]
                             +list(range(e+1, e+b+1))+[h+2])
                        signed = [1-q]*e+[-q]*b+[-v-1, t, g]
                        check = inspect(w, signed, h, y, t, extra)
                        assert check == (q, b, 0, 0, e, v, max(0, t-g))
    # Put a chain of c far-related horizontal blocks after the last
    # q-block. Each sees y near. A negative block later than y is in
    # the outer part, the positive tail consists of a single far chain.
    for t in range(3, 8):
        for b in range(1, t):
            v = t-b+1
            for g in {b, t-1, t}:
                for c in range(1, t+3):
                    for outer in (0, 1):
                        # order Q, C, y, A (optional), h, S.
                        y = b+c
                        h = y+1+outer
                        w = ([h+1]+[-j for j in range(y, b, -1)]+[-y-1]
                             +([-y-2] if outer else [])+list(range(1, b+1))
                             +list(range(h+2, h+g+2)))
                        a = max(1, 2+g-t)
                        r = (a+1)*outer
                        s = r+v+1
                        middle = [max(1, 1+c-i+g-t) for i in range(c)]
                        q = max(middle[0]+r+1, b+1-t+max(
                            c+g, middle[0]+1+s, s+1+g))
                        signed = [-q]*b+middle+[-s]+[a]*outer+[t]+[-1]*g
                        out = inspect(w, signed, h, y, t, extra)
                        assert out[:3] == (q, b, 0) and out[5] == v, (out, w, signed)
    print("targeted", dict(sorted(extra.items())))
    stats.update(extra)
    print("total", dict(sorted(stats.items())))


if __name__ == "__main__":
    main()
