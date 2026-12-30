"""Semicircle inequalities and projected dimensions for 加长后的区间与块长差额.md."""
from collections import Counter
from itertools import combinations, permutations, product
from random import Random

from bands import B, u
from interval_wedge import axes, linear_combination, peak, PRIME, rank


def longer(word):
    return tuple((j, s+1 if s > 0 else s-1) for j, s in word)


def rows(word):
    """Use the actual later G rank in each successive subword."""
    while word:
        i = word.index(min(word))
        s = word[i][1]
        g = word[:i] if s > 0 else word[i+1:]
        yield abs(s), max(0, peak(longer(g))-1)
        word = word[:i]+word[i+1:]


def phi(s, b, t):
    if b < s:
        return B(s, t)-B(b, t)
    return min(s, max(0, t+s-b))


def random_columns(word, rng):
    """Ranks are lambda of longer blocks. Do not add the usual extra 1."""
    w = longer(word)
    n = len(word)
    cap = {(i, j): peak(w[i:j]) for i in range(n+1) for j in range(i, n+1)}
    for i, j in combinations(range(n), 2):
        assert cap[i, j]+cap[i+1, j+1] >= cap[i, j+1]+cap[i+1, j]
    flag = {}
    for i in range(n):
        flag[i, i] = []
        for j in range(i+1, n+1):
            parent = flag[i-1, j] if i else axes(cap[0, n])
            extra = cap[i, j]-cap[i, j-1]
            flag[i, j] = flag[i, j-1] + [
                linear_combination(parent, rng) for _ in range(extra)]
    return [flag[i, i+1] for i in range(n)]


def projected(columns, t):
    for block in columns:
        for x, y in combinations(block, 2):
            row = {}
            for i, (a, b) in enumerate(zip(x, y)):
                for j in range(t):
                    z = (a*y[j]-b*x[j]) % PRIME
                    if z:
                        row[i*t+j] = z
            yield row


def check(word, stats, rng=None):
    r = peak(longer(word))-1
    f = peak(word)
    c = max(abs(s) for _, s in word)
    data = list(rows(word))
    assert c <= f <= r
    stats["words"] += 1
    need = []
    for t in range(1, r+1):
        v = [u(s, max(s-1, b), t) for s, b in data]
        e = [int(0 < x < min(t, s)) for x, (s, _) in zip(v, data)]
        upper = [phi(s, b, t) for s, b in data]
        assert all(a+d <= z for a, d, z in zip(v, e, upper))
        assert sum(upper) <= B(r, t)
        assert sum(v) <= B(r, t)-min(t, r-c)
        need.append(sum(upper))
        stats["widths"] += 1
        stats["extra cells"] += sum(e)
        stats["cap equality with r>c"] += int(r > c and sum(v) == B(r, t)-min(t, r-c))
    if rng:
        for attempt in range(5):
            columns = random_columns(word, rng)
            if all(z <= rank(projected(columns, t)) <= B(r, t)
                   for t, z in enumerate(need, 1)):
                stats["projection tests"] += len(need)
                break
        else:
            raise AssertionError(word)


def tight(r, c):
    a = [(r-j+1, min(c, j)) for j in range(1, r+1)]
    h = max(0, r-c-1)
    b = [(r+h-j+1, j) for j in range(1, h+1)]
    return tuple(a+b)


def main():
    if not __debug__:
        raise RuntimeError("Use Python without -O")
    rng = Random(4025)
    stats = Counter()
    for n in range(1, 5):
        for perm in permutations(range(1, n+1)):
            for vals in product((-2, -1, 1, 2), repeat=n):
                word = tuple(zip(perm, vals))
                check(word, stats, rng if rng.randrange(50) == 0 else None)
    for _ in range(2500):
        n = rng.randrange(2, 12)
        word = tuple((i, rng.choice((-1, 1))*rng.randrange(1, 7))
                     for i in rng.sample(range(1, n+1), n))
        check(word, stats)
    print("tests", dict(stats), flush=True)
    hits = 0
    for r in range(1, 25):
        for c in range(max(1, r//2), r+1):
            word = tight(r, c)
            assert peak(longer(word)) == r+1
            data = list(rows(word))
            for t in range(1, r+1):
                assert sum(u(s, max(s-1, b), t) for s, b in data) == B(r, t)-min(t, r-c)
                hits += 1
    print("sharp widths", hits)


if __name__ == "__main__":
    main()
