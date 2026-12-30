"""Down-closed regions, fixed pairs and tight width one. Standard Python 3.10+."""
from collections import Counter
from itertools import permutations, product
from functools import lru_cache
from random import Random
from math import comb


def weighted(values, weights, sign):
    """Longest subsequence, positive sign for increasing."""
    ending = []
    for j, a in enumerate(values):
        ending.append(weights[abs(a)-1]+max((ending[k] for k in range(j)
                                            if sign*(a-values[k]) > 0), default=0))
    return max(ending, default=0)


def rectangles(word, c, d):
    A, B = weighted(word, c, 1), weighted(word, d, -1)
    cells = []
    for j, a in enumerate(word):
        i = abs(a)-1

        def neighbours(sign):
            return [b for k, b in enumerate(word)
                    if abs(b) > abs(a) and sign*(j-k)*(a-b) > 0]
        x = weighted(neighbours(1), c, 1)
        y = weighted(neighbours(-1), d, -1)
        assert x+c[i] <= A and y+d[i] <= B
        cells.append((x, y, c[i], d[i]))
    return A, B, cells


def check_grid(word, c, d, stats, brute=False):
    A, B, cells = rectangles(word, c, d)
    table = [[-1]*B for _ in range(A)]
    for x, y, w, h in cells:
        for p in range(x, x+w):
            for q in range(y, y+h):
                table[p][q] += 1

    # Maximum excess using nonincreasing heights at successive columns.
    best = [0]*(B+1)
    for col in table:
        for j in range(B-1, -1, -1):
            best[j] = max(best[j], best[j+1])
        s = 0
        for j, v in enumerate(col):
            s += v
            best[j+1] += s
    assert max(best) == 0, (word, c, d, table, best)
    stats["permutations"] += 1
    stats["overlaps"] += any(max(col) > 0 for col in table)
    stats["regions"] += comb(A+B, A)
    if brute:
        def rec(i, upper, acc):
            if i == A:
                assert acc <= 0
                return 1
            count = 0
            for j in range(upper+1):
                count += rec(i+1, j, acc+sum(table[i][:j]))
            return count
        stats["explicit"] += rec(0, B, 0)


def test_grids():
    stats = Counter()
    for n in range(1, 7):
        for order in permutations(range(1, n+1)):
            for signs in product((-1, 1), repeat=n):
                word = [x*y for x, y in zip(signs, order)]
                check_grid(word, [1]*n, [1]*n, stats, True)
    print("unit sizes", dict(stats), flush=True)
    stats = Counter()
    rng = Random(798456)
    for i in range(10000):
        n = rng.randrange(1, 18)
        word = [j*rng.choice((-1, 1)) for j in range(1, n+1)]
        rng.shuffle(word)
        c = [rng.randrange(1, 6) for _ in word]
        d = [rng.randrange(1, 6) for _ in word]
        check_grid(word, c, d, stats)
    print("weighted", dict(stats), flush=True)


def check_word(word, sizes, pref, stats):
    """Use the two ranks independently. 'pref' is +1 for counterclockwise."""
    n = len(word)
    index = [0]*n
    for j, u in enumerate(word):
        index[abs(u)-1] = j if u > 0 else -j-1
    # Positive entries represent (1,position), negatives its opposite.
    a = [1 if j >= 0 else -1 for j in index]
    q = [j if j >= 0 else -j-1 for j in index]
    full = (1 << n)-1
    def sign(i, j):
        return a[i]*a[j]*(1 if q[j] > q[i] else -1)
    F = [sum(1 << j for j in range(i+1, n) if sign(i, j) == pref[i])
         for i in range(n)]
    G = [(full ^ ((2 << i)-1)) ^ F[i] for i in range(n)]

    @lru_cache(None)
    def rank(mask, strong):
        if not mask:
            return 0
        b = mask & -mask
        i = b.bit_length()-1
        return max(rank(mask ^ b, strong),
                   sizes[i]+strong*bool(F[i] & mask)+rank(mask & F[i], strong),
                   1+rank(mask & G[i], strong))

    def band(t, m):
        return sum(min(t, j) for j in range(1, m+1))

    def value(i, t):
        return min(sizes[i], max(0, sizes[i]+t-1-p[i]))

    for strong in [0, 1]:
        p = [max(sizes[i]-1, rank(G[i], strong)) for i in range(n)]
        M = max(max(p)+1, max(sizes[i]+rank(F[i], strong) for i in range(n)))
        assert rank(full, 0) <= M
        good = [i for i in range(n) if p[i]+1 == sizes[i]]
        cropped = [i for i in good if 1 < sizes[i] < M]
        pairs = [(i, j) for i in good for j in range(i+1, n)
                 if sizes[i]+sizes[j] == M and (F[i] >> j) & 1]
        tight = False
        if strong:
            assert len(good) <= M
            assert len(cropped) <= max(0, M-2)
            if len(good) == M or M >= 3 and len(cropped) == M-2:
                tight = True
                assert pairs or any(sizes[i] >= M-1 for i in good)
                stats["tight"] += 1
                if not pairs and M >= 3 and any(sizes[i] == M-1 for i in good):
                    stats["near end"] += 1
        if not tight and not pairs:
            continue
        for t in range(1, M+1):
            assert sum(value(i, t) for i in range(n)) <= band(t, M)
        for h, k in pairs:
            stats["pairs"] += 1
            stats["nonempty prefix"] += (h > 0)
            u, v = sizes[h], sizes[k]
            assert all(sign(i, h) != sign(i, k) for i in range(h))
            if len({sign(i, h)*pref[i] for i in range(h)}) == 2:
                stats["mixed prefix"] += 1
            for t in range(1, M+1):
                assert sum(value(i, t) for i in range(h)) <= band(t, M)-band(t, u)-band(t, v)
            for l in range(1, (M+1)//2+1):
                prices = [comb(sizes[i], l)*comb(M-1-p[i], l-1) for i in range(n)]
                assert sum(prices[:h]) <= comb(u, l)*comb(v, l)
                assert sum(prices) <= comb(M+1, 2*l)
                stats["moments"] += 1
    stats["words"] += 1


def test_words():
    stats = Counter()
    for n in range(1, 5):
        for order in permutations(range(1, n+1)):
            # Global reversal of all directions preserves every comparison.
            for signs in product((-1, 1), repeat=n-1):
                word = [order[0]]+[x*y for x, y in zip(order[1:], signs)]
                for u in product((-2, -1, 1, 2), repeat=n):
                    check_word(word, list(map(abs, u)), [1 if s > 0 else -1 for s in u], stats)
    print("small words", dict(stats), flush=True)
    stats = Counter()
    rng = Random(506982)
    for rep in range(3000):
        h = rng.randrange(1, 12)
        part = [j*rng.choice((-1, 1)) for j in range(1, h+1)]
        rng.shuffle(part)
        word = [h+1]+part+[h+2]
        s = [rng.randrange(1, 4) for _ in range(h)]
        if rep % 3 == 0:
            s.extend([sum(s)+1, sum(s)+1])
        else:
            s.extend([rng.randrange(1, sum(s)+2), rng.randrange(1, sum(s)+2)])
        pref = [rng.choice((-1, 1)) for _ in range(h)]+[1, 1]
        check_word(word, s, pref, stats)
    print("selected directions", dict(stats), flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Use ordinary Python without -O")
    test_grids()
    test_words()
