"""Auxiliary positions and the two complementary counts, Python 3.10+."""
from collections import Counter
from functools import lru_cache
from itertools import combinations_with_replacement, permutations, product
from math import comb
from random import Random

from rectangle_order import weighted


def first(word, costs, bounds):
    # Keep auxiliary positions implicit. An increasing subsequence on P
    # can start with every auxiliary position before its first original.
    out = {}
    for j, z in enumerate(word):
        h = abs(z)
        prefix = [i for i in range(j) if word[i] < -h]
        values = []
        for k, i in enumerate(prefix):
            r = max([bounds[i]]+[values[l] for l in range(k)
                                  if word[prefix[l]] < word[i]])
            values.append(r+costs[-word[i]-1])
        right = [u for u in word[j+1:] if u > h]
        out[h] = max([bounds[j]]+values)+weighted(right, costs, 1)
    return [out[i+1] for i in range(len(word))]


def slow(word, costs, bounds):
    # Explicit interleaving, for comparison.
    aux = list(range(-len(word)-max(bounds), -len(word)))
    tape = []
    table = []
    last = 0
    for j, z in enumerate(word):
        tape += aux[last:bounds[j]]
        last = bounds[j]
        h = abs(z)
        left = [u for u in tape if u < -h]
        right = [u for u in word[j+1:] if u > h]
        table.append((h, weighted(left, costs+[1]*len(aux), 1)+weighted(right, costs, 1)))
        if z < 0:
            tape.append(z)
    return [x for _, x in sorted(table)]


def grid(word, c, d, l, r, stats, explicit):
    x = first(word, c, l)
    y = first(word[::-1], d, r[::-1])
    if explicit:
        assert x == slow(word, c, l)
        assert y == slow(word[::-1], d, r[::-1])
    M = max(max(xi+ci for xi, ci in zip(x, c)), max(yi+di for yi, di in zip(y, d)))
    # M can be increased without enlarging any small rectangle.
    f = [[-int(any(u <= i and v <= j for u, v in zip(l, r)))
          for j in range(M)] for i in range(M)]
    for xi, yi, ci, di in zip(x, y, c, d):
        for i in range(xi, xi+ci):
            for j in range(yi, yi+di):
                f[i][j] += 1
    # Choose every nonincreasing sequence of column heights by DP.
    dp = [0]*(M+1)
    for col in f:
        for j in range(M-1, -1, -1):
            dp[j] = max(dp[j], dp[j+1])
        s = 0
        for j, z in enumerate(col):
            s += z
            dp[j+1] += s
    assert max(dp) == 0, (word, c, d, l, r, f)
    stats["inputs"] += 1
    stats["overlap"] += any(max(a) > 0 for a in f)
    stats["three cuts"] += len(set(zip(l, r))) >= 3
    return x, y


def test_grid():
    stats = Counter()
    for n in range(1, 4):
        for p in permutations(range(1, n+1)):
            for signs in product([-1, 1], repeat=n):
                w = [a*b for a, b in zip(p, signs)]
                for l in combinations_with_replacement(range(3), n):
                    for u in combinations_with_replacement(range(3), n):
                        grid(w, [1]*n, [1]*n, l, u[::-1], stats, True)
    print("exhaustive", dict(stats), flush=True)
    stats = Counter()
    rng = Random(145997)
    for rep in range(6000):
        n = rng.randint(1, 13)
        w = [i*rng.choice((-1, 1)) for i in range(1, n+1)]
        rng.shuffle(w)
        c = [rng.randrange(1, 5) for _ in w]
        d = [rng.randrange(1, 5) for _ in w]
        l = sorted(rng.choices(range(n+1), k=n))
        r = sorted(rng.choices(range(n+1), k=n), reverse=True)
        grid(w, c, d, l, r, stats, True)
    print("weighted", dict(stats), flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Use ordinary Python without -O")
    test_grid()
