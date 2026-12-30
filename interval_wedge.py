"""Independent checks for 区间秩与外代数.md. Python 3.10+ and standard library.

A word lists (block number, signed size) in angular order. Negative sizes
denote decreasing blocks. The modular calculation tests actual exterior
products, independently of the formula for their predicted total rank.
"""
from argparse import ArgumentParser
from functools import lru_cache
from itertools import combinations, permutations, product
from math import comb
from random import Random

from rotation_balls import C as cap

EXAMPLE = ((3, -2), (1, 2), (4, 1), (2, 1))
PRIME = 1000003


def expand(word):
    start = {}
    length = 0
    for tag, size in sorted(word):
        assert tag not in start and size
        start[tag] = length
        length += abs(size)
    out = []
    for tag, size in word:
        a = start[tag]
        block = range(a+1, a+1+abs(size))
        out.extend(block if size > 0 else reversed(block))
    return out


def peak(word):
    seq = expand(word)
    def rising(seq):
        lens = []
        for j, x in enumerate(seq):
            lens.append(1+max((lens[i] for i in range(j) if seq[i] < x), default=0))
        return lens
    up, down = rising(seq), rising(seq[::-1])[::-1]
    return max((a+b-1 for a, b in zip(up, down)), default=0)


def trace(word):
    while word:
        i = min(range(len(word)), key=word.__getitem__)
        size = word[i][1]
        s = abs(size)
        l, r = peak(word[:i]), peak(word[i+1:])
        beta, gamma = (l, r) if size > 0 else (r, l)
        rest = word[:i]+word[i+1:]
        assert peak(word) == max(peak(rest), beta+1, s+gamma)
        yield s, beta
        word = rest


@lru_cache(None)
def F(m, k, h):
    return sum(comb(j, k)*comb(m-j, k-1) for j in range(1, h+1))


def J(m, k, s, beta):
    if s > beta:
        return F(m, k, s)-F(m, k, beta)
    return comb(s, k)*comb(m-beta-1, k-1)


def totals(word, m):
    h = peak(word)
    assert h <= m
    data = list(trace(word))
    pairs = [(sum(J(m, k, s, b) for s, b in data), F(m, k, h))
             for k in range(1, (m+1)//2+1)]
    assert all(need <= limit for need, limit in pairs)
    assert sum(need for need, _ in pairs) == sum(cap(m, s-1, m-b) for s, b in data)
    assert sum(limit for _, limit in pairs) == sum(comb(m, j) for j in range(h))
    return pairs


def table(word):
    n = len(word)
    # Half-open block intervals in this file.
    r = {(a, b): 1+peak(word[a:b]) if a < b else 0
         for a in range(n+1) for b in range(a, n+1)}
    for a, b in combinations(range(n), 2):
        assert r[a, b]+r[a+1, b+1] >= r[a, b+1]+r[a+1, b]
    return r


def coordinate(word, m):
    if not word:
        return
    # Reverse all blocks if necessary so that the distinguished one rises.
    if min(word)[1] < 0:
        word = tuple((t, -n) for t, n in reversed(word))
    n = len(word)
    mid = word.index(min(word))
    r = table(word)
    sets, queue = [], [[] for _ in word]
    size = 0
    for a in range(n):
        old = queue[a]
        extra = r[a, a+1]-len(old)
        assert extra >= 0
        fresh = list(range(size, size+extra))
        size += extra
        slots = fresh+old
        sets.append(set(slots))
        used = 0
        for b in range(a+1, n):
            c = r[a, b]+r[a+1, b+1]-r[a, b+1]-r[a+1, b]
            queue[b].extend(slots[used:used+c])
            used += c
        assert used <= len(slots)
        if a == mid:
            assert used <= min(1, extra)
    assert size == r[0, n] <= m+1
    for a, b in combinations(range(n+1), 2):
        assert len(set().union(*sets[a:b])) == r[a, b]
    u, t, w = set().union(*sets[:mid]), sets[mid], set().union(*sets[mid+1:])
    assert not u & t & w and len(u | w) == min(size, len(u)+len(w))
    beta = peak(word[:mid])
    for k in range(1, (m+1)//2+1):
        direct = sum(len(t.intersection(z)) > k and len(u.intersection(z)) <= k
                     and len(w.intersection(z)) <= k
                     for z in combinations(range(m+1), 2*k))
        assert direct == J(m, k, word[mid][1], beta)


def linear_combination(vectors, rng):
    coeff = [rng.randrange(PRIME) for _ in vectors]
    return tuple(sum(x*y for x, y in zip(coeff, row)) % PRIME for row in zip(*vectors))


def axes(n):
    return [tuple(int(j == i) for j in range(n)) for i in range(n)]


def flag_sample(word, m, rng):
    """Generate the polynomial parametrization of Section 3.2."""
    n = len(word)
    r = table(word)
    flag = {}
    for i in range(n):
        flag[i, i] = []
        for j in range(i+1, n+1):
            parent = flag[i-1, j] if i else axes(m+1)
            flag[i, j] = flag[i, j-1]+[
                linear_combination(parent, rng) for _ in range(r[i, j]-r[i, j-1])]
    # The span of this basis already equals the generic span of the block.
    return [flag[i, i+1] for i in range(n)]


def wedge(vectors):
    """Sparse coefficients in the ordered exterior basis, indexed by bit sets."""
    out = {0: 1}
    for v in vectors:
        next_row = {}
        for mask, val in out.items():
            for j, x in enumerate(v):
                if not x or mask & (1 << j):
                    continue
                bit = mask | (1 << j)
                sign = -1 if (mask >> (j+1)).bit_count() % 2 else 1
                next_row[bit] = (next_row.get(bit, 0)+sign*x*val) % PRIME
        out = {bit: x for bit, x in next_row.items() if x}
    return out


def rank(rows):
    basis = {}
    for row in rows:
        row = row.copy()
        while row:
            i = min(row)
            if i not in basis:
                inv = pow(row[i], -1, PRIME)
                basis[i] = {j: x*inv % PRIME for j, x in row.items()}
                break
            scale = row[i]
            for j, x in basis[i].items():
                v = (row.get(j, 0)-scale*x) % PRIME
                if v:
                    row[j] = v
                else:
                    row.pop(j, None)
    return len(basis)


def exterior(columns, m, k):
    unit = axes(m+1)
    return rank(wedge(a+b) for block in columns
                for a in combinations(block, k+1) for b in combinations(unit, k-1))


def check_matrix(word, m, rng):
    r = table(word)
    expected = totals(word, m)
    for _ in range(8):
        cols = flag_sample(word, m, rng)
        for a, b in combinations(range(len(word)+1), 2):
            assert rank(wedge([v]) for block in cols[a:b] for v in block) <= r[a, b]
        actual = [exterior(cols, m, k) for k in range(1, (m+1)//2+1)]
        if all(low <= value <= high for value, (low, high) in zip(actual, expected)):
            return actual
    raise AssertionError((word, m, expected, actual))


def check_lis(word, m, l, p):
    seq = expand(word)
    up = []
    for j, x in enumerate(seq):
        up.append(1+max((up[i] for i in range(j) if seq[i] < x), default=0))
    assert max(up, default=0) <= p <= l <= m and peak(word) <= l
    cost = sum(cap(m, s-1, m-b) for s, b in trace(word))
    bound = sum(comb(m, k) for k in range(p+1))-comb(m-l+p, p)
    assert cost <= bound
    return cost == bound


def tests():
    count = 0
    for n in range(1, 5):
        for order in permutations(range(1, n+1)):
            for runs in product((1, 2, -2, 3, -3), repeat=n):
                word = tuple(zip(order, runs))
                l = peak(word)
                for m in (l, l+2):
                    totals(word, m)
                if min(runs) > 0:
                    seq = expand(word)
                    vals = []
                    for j, x in enumerate(seq):
                        vals.append(1+max((vals[i] for i in range(j) if seq[i] < x), default=0))
                    check_lis(word, l+2, l, max(vals))
                count += 1
    print('words through four blocks, lengths at most three', count)
    rng = Random(1129)
    coord = linear = 0
    for n in range(1, 8):
        for _ in range(25):
            order = rng.sample(range(1, n+1), n)
            word = tuple(zip(order, rng.choices((1, 2, -2, 3, -3), k=n)))
            l = peak(word)
            if l <= 10:
                coordinate(word, l)
                coord += 1
            if l <= 7:
                check_matrix(word, l, rng)
                linear += 1
    print('coordinate realizations', coord, 'exterior rank tests', linear)
    sharp = 0
    for m in range(1, 21):
        for l in range(m+1):
            word = tuple((j, l+1-j) for j in range(l, 0, -1))
            assert all(a == b for a, b in totals(word, m))
            sharp += 1
    print('simultaneous sharpness tests', sharp)
    boxes = 0
    for m in range(1, 14):
        for l in range(m+1):
            for p in range(l+1):
                word = tuple((j, min(p, l+1-j)) for j in range(l, 0, -1)) if p else ()
                assert check_lis(word, m, l, p)
                boxes += 1
    print('additional increasing length, equality tests', boxes)


def main():
    if not __debug__:
        raise RuntimeError('assertions are required')
    p = ArgumentParser(description=__doc__)
    p.add_argument('--test', action='store_true')
    args = p.parse_args()
    if args.test:
        tests()
    m = peak(EXAMPLE)
    coordinate(EXAMPLE, m)
    print('word', expand(EXAMPLE), 'm', m)
    print('block lengths and beta, in deletion order', list(trace(EXAMPLE)))
    print('per k (lower, upper)', totals(EXAMPLE, m))
    print('ranks of the sums', check_matrix(EXAMPLE, m, Random(30)))


if __name__ == '__main__':
    main()
