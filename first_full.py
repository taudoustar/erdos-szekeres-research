"""Check the anchor and the two simultaneous widths in 满额块前的截断与列数.md.
Python 3.10+ with assertions and local modules.
"""
from collections import Counter
from functools import lru_cache
from itertools import permutations, product
from random import Random

from circle_cap import data
from common_side import columns, down, unpack


def tri(n):
    return n*(n+1)//2


def band(r, t):
    return tri(r)-tri(max(r-t, 0))


def bits(U):
    while U:
        i = (U & -U).bit_length()-1
        yield i
        U ^= 1 << i


def measure(s, F):
    n = len(s)
    U = (1 << n)-1
    G = [((U >> (i+1)) << (i+1)) ^ F[i] for i in range(n)]

    @lru_cache(None)
    def rank(A, extra=0):
        if not A:
            return 0
        i = (A & -A).bit_length()-1
        q = rank(A & F[i], extra)
        return max(rank(A ^ (1 << i), extra), 1+rank(A & G[i], extra),
                   s[i]+q+(extra if q else 0))

    p = [max(s[i]-1, rank(G[i], 1)) for i in range(n)]
    M = max(max(p)+1, max(s[i]+rank(F[i], 1) for i in range(n)))
    return M, p, G, rank


def anchor(w, eps, s, F, h, t, M, p, v, G, rank, stats):
    n = len(w)
    x = s[h]
    q = M-x
    S = F[h]
    r = rank(S)
    assert r <= q and all((F[i] >> h) & 1 for i in range(h))
    theta = [0]*n
    for k, a in enumerate(w):
        theta[abs(a)-1] = k+n*(a < 0)
    angle = [((a-theta[h])*eps[h]) % (2*n) for a in theta]
    assert all(0 < angle[i] < n for i in bits(S))
    positions = sorted(range(h), key=lambda i: angle[i] % n)
    prefix = [i+1 if angle[i] < n else -i-1 for i in positions]
    word, owner = unpack(prefix, s[:h], [True]*h)
    kept = set()
    deleted = []
    for i in reversed(range(h)):
        arc = [a for a in word if a in kept and (G[i] >> owner[a]) & 1]
        layers = columns(arc, stats)
        if len(layers) == t:
            assert p[i] == t and len(layers[-1]) == 1
            deleted.append((i, owner[layers[-1][0]]))
            kept.difference_update(layers[-1])
        kept.update(a for a in word if owner[a] == i)
        assert down(a for a in word if a in kept) <= t
    weight = Counter(owner[a] for a in kept)
    b = len(weight)
    Z = sum(weight.values())-sum(v[:h])
    assert Z == sum(max(0, y+1-t) for y in p[:h])-len(deleted) >= 0
    simple = not deleted and Z == 0
    stats["anchors"] += 1
    stats["short" if simple else "inflated"] += 1
    if deleted:
        assert b >= t
        stats["removed"] += len(deleted)
    tight = bool(deleted and r and Z == 0 and b == t)
    if tight:
        i, dropped = deleted[-1]
        assert i == 0 and max(weight) < dropped
        stats["last case"] += 1
    # The list in angular order carries increasing labels within each row.
    inflate = int(not simple)
    lengths = [weight[i]+inflate if weight[i] else 0 for i in range(h)]
    labels, row = unpack(prefix, lengths, [True]*h)
    groups = [[] for _ in range(q+inflate)]
    lengths = [0]*len(labels)
    for k in reversed(range(len(labels))):
        depth = 1+max((lengths[j] for j in range(k+1, len(labels))
                       if labels[j] > labels[k]), default=0)
        lengths[k] = depth
        groups[depth-1].append(row[labels[k]])
    for j, group in enumerate(groups, 1):
        if not group:
            continue
        assert len(set(group)) == len(group) <= t
        g = max(0, r-max(0, q-j))
        a = max(angle[i] % n for i in group)
        left = sum(1 << i for i in bits(S) if angle[i] < a)
        assert rank(left) <= max(0, q-j)
        right = S ^ left
        assert rank(right) >= g
        A = right
        for i in sorted(group, reverse=True):
            assert not A & ~G[i]
            A |= 1 << i
        assert len(group)+rank(right) <= 1+p[min(group)] <= t+inflate
        if tight and g == 1:
            assert len(group) < t
        stats["occupied"] += 1
    assert sum(v[:h])+band(r, t) <= q*t
    assert sum(v[i] for i in bits(G[h]))+t <= band(x, t)
    assert sum(v[i] for i in bits(S)) <= band(r, t)
    assert sum(v) <= band(M, t)

def check(w, sizes, stats, ts=None, examples=False):
    eps = [1 if x > 0 else -1 for x in sizes]
    F = data(w, sizes)
    s = list(map(abs, sizes))
    n = len(s)
    M, p, G, rank = measure(s, F)
    if ts is None:
        ts = range(max(2, max(y+2-x for y, x in zip(p, s))), M+1)
    for t in ts:
        v = [x-max(0, y+1-t) for x, y in zip(s, p)]
        assert min(v) > 0
        full = sum(1 << i for i in range(n) if v[i] == t)
        count = full.bit_count()
        E = sum(u < min(x, t) for u, x in zip(v, s))
        D = tri(max(0, t-1-v[0]))
        V = sum(v)
        assert V+E <= band(M, t)+1+D
        assert V-count <= band(M, t-1)+1+D
        stack = [full] if full else []
        branches = 0
        while stack:
            mask = stack.pop()
            i = next(bits(mask))
            a, b = mask & F[i], mask & G[i]
            branches += int(bool(a and b))
            stack.extend(A for A in (a, b) if A)
        assert count+branches*(t-1) <= M-t+1
        stats["widths"] += 1
        stats["branches"] += branches
        for h in bits(full):
            if h and max(p[:h]) <= t and max(p[:h]) < s[h]:
                anchor(w, eps, s, F, h, t, M, p, v, G, rank, stats)
        if examples:
            assert max(p[:t+1]) == t and v[t+1] == t


def main():
    stats = Counter()
    # Rotate so the earliest point is first, and reflect to fix its side.
    for n in range(1, 5):
        for perm in permutations(range(2, n+1)):
            for signs in product((-1, 1), repeat=n-1):
                w = (1,)+tuple(x*y for x, y in zip(perm, signs))
                for sizes in product((-3, -2, -1, 1, 2, 3), repeat=n):
                    if sizes[0] > 0:
                        check(w, sizes, stats)
                        stats["small"] += 1
    rng = Random(67118)
    for _ in range(9000):
        n = rng.randrange(3, 14)
        w = tuple(i*rng.choice((-1, 1)) for i in rng.sample(range(1, n+1), n))
        sizes = tuple(rng.randint(1, 7)*rng.choice((-1, 1)) for _ in range(n))
        check(w, sizes, stats)
        stats["random"] += 1
    for t in range(2, 17):
        for r in (1, t, t+1):
            h = t+2
            w = (h, h+1, *range(1, h))
            sizes = (*range(-t-1, 0), h, r)
            before = stats["last case"]
            check(w, sizes, stats, [t], True)
            assert stats["last case"] > before
            stats["targeted"] += 1
    print(dict(sorted(stats.items())))


if __name__ == "__main__":
    main()
