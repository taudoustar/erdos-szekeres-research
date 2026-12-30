"""Check the circular uses of the interval reordering.

Python 3.10+. Convention as in circle_blocks.py. Use c=(1,0). In w the
actual directions are sign(x)*(1,position). In the window of signed unit
labels in common_side.py their signs are reversed.
"""
from collections import Counter
from random import Random

from circle_cap import data, short
from common_side import columns, down, rank, unpack, up
from interval_wedge import F, J
from reorient import reorient
from turn_strips import measure

EXAMPLE = (3, 4, -6, 2, -5, 1), (-2, -2, 2, 2, -2, -2), 2


def band(r, t):
    return sum(min(i, t) for i in range(1, r+1))


def splice(w, lengths, pref, prefix, active, budgets, t, r, stats, q=None):
    # active is the set after discarding the anchor and its other side
    # (or simply the entire word in the one-tail test).
    sizes = list(map(abs, lengths))
    values = [max(0, s-max(0, p+1-t)) for s, p in zip(sizes, budgets)]
    part = [x for x in w if abs(x)-1 in active and abs(x) > prefix]
    left, right = [x for x in part if x < 0], [x for x in part if x > 0]
    assert part == right + left
    tail = [(abs(x), lengths[abs(x)-1]) for x in left+right]
    labels = reorient(tail, t, len(left))
    near = [False]*len(w)
    for x in w:
        near[abs(x)-1] = x*lengths[abs(x)-1] < 0
    original, owner = unpack(w, sizes, near)
    offset = max(map(abs, original))
    chunks = {}
    for x, c in zip(left+right, labels):
        i = abs(x)-1
        assert values[i] <= len(c)
        chunks[i] = [(-1 if x > 0 else 1)*(offset+h) for h in c[:values[i]]]
    for i in range(prefix):
        assert near[i]
        chunks[i] = [a for a in original if owner[a] == i]
    full = [a for x in w for a in chunks.get(abs(x)-1, [])]
    assert rank(full) <= r
    if q is not None:
        assert up(full) <= q
    for i, c in chunks.items():
        owner.update((a, i) for a in c)
    kept = {a for a in full if owner[a] >= prefix}
    assert down([a for a in full if a in kept]) <= t
    for i in reversed(range(prefix)):
        if not values[i]:
            continue
        before = len(kept)
        arc = [a for a in full if a in kept and not (pref[i] >> owner[a] & 1)]
        assert rank(arc) <= budgets[i]
        groups = columns(arc, stats)
        assert len(groups) <= t
        if len(groups) == t:
            assert len(groups[-1]) <= budgets[i]+1-t
            kept.difference_update(groups[-1])
            stats['removed columns'] += 1
        kept.update(chunks[i])
        assert len(kept) >= before+values[i]
        assert down([a for a in full if a in kept]) <= t
    assert sum(values[i] for i in active) <= len(kept) <= band(r, t)
    if q is not None:
        assert len(kept) <= q*t
        stats['anchor widths'] += 1
    else:
        stats['tail widths'] += 1


def scenario(w, signed, b, stats, rng):
    sizes = list(map(abs, signed))
    pref = data(w, signed)
    r, beta, _ = measure(sizes, pref)
    p = [max(a-1, g) for a, g in zip(sizes, beta)]
    n = len(w)
    for t in {1, rng.randint(1, r), max(1, r//2)}:
        splice(w, signed, pref, b, set(range(n)), p, t, r, stats)
    for k in range(1, (r+1)//2+1):
        assert sum(J(r, k, a, g) for a, g in zip(sizes, beta)) <= F(r, k, r)
        stats['terms'] += 1
    stats['nonlinear'] += int(not short(w, list(range(n))))
    stats['tails'] += 1


def anchor(w, signed, h, stats, rng):
    # Put the anchor first in angular order, with its F side positive.
    assert w[0] == h+1 and signed[h] > 0
    assert all(x*signed[abs(x)-1] < 0 for x in w if abs(x) <= h)
    sizes = list(map(abs, signed))
    pref = data(w, signed)
    _, beta, _ = measure(sizes, pref)
    sizes[h] = max(sizes[h], beta[h]+1)
    signed[h] = sizes[h]
    r, beta, _ = measure(sizes, pref)
    p = [max(a-1, g) for a, g in zip(sizes, beta)]
    active = set(range(h)) | {i for i in range(h+1, len(w)) if pref[h] >> i & 1}
    q = r-sizes[h]
    for t in {1, rng.randint(1, sizes[h]), sizes[h]}:
        splice(w, signed, pref, h, active, p, t, r, stats, q=q)
        assert sum(max(0, s-max(0, b+1-t)) for s, b in zip(sizes, p)) <= band(r, t)
        stats['long cuts'] += int(any(p[i] >= t+2 and sizes[i]+t > p[i]+1
                                      for i in range(h)))
    stats['anchors'] += 1


def main():
    if not __debug__:
        raise RuntimeError('Enable assertions')
    rng = Random(129092)
    stats = Counter()
    scenario(*EXAMPLE, stats, rng)
    w, s, b = EXAMPLE
    r, beta, gamma = measure(list(map(abs, s)), data(w, s))
    assert (r, beta, gamma) == (8, [4, 2, 4, 4, 0, 0], [6, 4, 2, 0, 2, 0])
    normals = [x*(1 if s[abs(x)-1] > 0 else -1) for x in w]
    assert not short(normals, [0, 1, 4]) and not short(w, list(range(1, 6)))
    for _ in range(3000):
        n = rng.randint(3, 12)
        b = rng.randint(1, n-1)
        c = rng.randint(0, n-b)
        perm = rng.sample(range(1, n+1), n)
        w = []
        s = [rng.choice([-1, 1])*rng.randint(1, 5) for _ in perm]
        for value in perm:
            if value <= b:
                w.append(value if s[value-1] < 0 else -value)
            else:
                w.append(value if c > 0 else -value)
                c -= 1
        scenario(w, s, b, stats, rng)
        w = [b+1] + [x for x in w if abs(x) != b+1]
        rng.shuffle(perm)
        w[1:] = sorted(w[1:], key=lambda x: perm[abs(x)-1])
        s[b] = abs(s[b])
        anchor(w, s, b, stats, rng)
    print(dict(sorted(stats.items())))


if __name__ == '__main__':
    main()
