"""Construct the simultaneous interval reordering in 区间重排与任意截断.md.

Python 3.10+, standard library. Data are in angular order. Entry (i, s)
has chronological label i. A positive s means increasing within a block.
The cut separates the first cut blocks from the rest.
"""
from argparse import ArgumentParser
from bisect import bisect_left
from collections import Counter
from itertools import permutations, product
from random import Random

from interval_wedge import expand, peak


def down_starts(values):
    """Longest decreasing subsequence starting at each position."""
    ends, answer = [], []
    for value in reversed(values):
        j = bisect_left(ends, value)
        answer.append(j+1)
        if j == len(ends):
            ends.append(value)
        else:
            ends[j] = value
    return answer[::-1]


def peak_length(values):
    ends, best = [], 0
    for x, d in zip(values, down_starts(values)):
        j = bisect_left(ends, x)
        best = max(best, j+d)
        if j == len(ends):
            ends.append(x)
        else:
            ends[j] = x
    return best


def increasing(values):
    return max(down_starts(values[::-1]), default=0)


def compressed(keys):
    rank = {key: i+1 for i, key in enumerate(sorted(keys))}
    assert len(rank) == len(keys)
    return [rank[key] for key in keys]


def right_g(left, right, s, v):
    """Normalize by decreasing depth, move shallow right labels below the left."""
    n = len(left)
    depth = down_starts(left+right)
    keys = [(1, depth[i], i) for i in range(n)]
    # Marker j lies between depths s-j and s-j+1 on the low side.
    keys.extend((0, s-1-j, len(depth)) for j in range(v))
    keys.extend((int(depth[i] > s), depth[i], i)
                for i in range(n, len(depth)))
    return compressed(keys)


def left_g(left, right, v, delta, prices):
    """Keep relative orders on both sides of the threshold."""
    levels = [None]*len(right)
    for end, p in prices:
        for i, d in enumerate(down_starts(right[:end])):
            z = p+1-d
            if levels[i] is None or z < levels[i]:
                levels[i] = z
    assert all(z is not None and z > 0 for z in levels)
    keys = [(2, x) for x in left]
    keys.extend((1, j) for j in range(v))
    keys.extend((0 if z > delta else 2, x) for x, z in zip(right, levels))
    return compressed(keys)


def check(word, parts, t, cut, stats):
    """Independent quadratic peak computation on the original intervals."""
    y = sum(parts, [])
    assert sorted(y) == list(range(1, len(y)+1))
    assert increasing(sum(parts[cut:], [])) <= t
    assert increasing(sum(parts[:cut], [])[::-1]) <= t
    for i in range(len(word)):
        for j in range(i+1, len(word)+1):
            z = sum(parts[i:j], [])
            assert peak_length(z) <= peak(word[i:j]), (word, t, cut, parts, i, j)
            stats['intervals'] += 1
    stats['checks'] += 1


def reorient(word, t, cut=0, stats=None, audit=False):
    """Output a list for each original position, with globally distinct labels.

    Empty positions are retained. To use higher budgets, delete surplus units
    in the returned lists. Relative order on the remaining labels is sufficient.
    """
    word = tuple(word)
    assert 0 <= cut <= len(word) and t >= 1
    assert all(s for _, s in word) and len(set(i for i, _ in word)) == len(word)
    if stats is None:
        stats = Counter()

    def rec(w, c):
        if not w:
            return []
        j = min(range(len(w)), key=lambda k: w[k][0])
        if j < c:
            stats['reflections'] += 1
            rev = tuple((i, -s) for i, s in reversed(w))
            return [z[::-1] for z in reversed(rec(rev, len(w)-c))]

        old = rec(w[:j]+w[j+1:], c)
        a, b = sum(old[:j], []), sum(old[j:], [])
        s = abs(w[j][1])
        inc = w[j][1] > 0
        g = max(s-1, peak_length(expand(w[:j] if inc else w[j+1:])))
        delta = g+1-s
        v = max(0, min(s, t-delta))
        if not v:
            out = old[:j]+[[]]+old[j:]
            stats['skipped'] += 1
        else:
            if inc:
                prices, end = [], 0
                for k in range(j+1, len(w)):
                    end += len(old[k-1])
                    if old[k-1]:
                        prices.append((end, peak_length(expand(w[:k+1]))-s))
                y = left_g(a, b, v, delta, prices)
                stats['G left'] += 1
                stats['G left positive delta'] += int(delta > 0)
            else:
                y = right_g(a, b, s, v)
                stats['G right'] += 1
                stats['G right positive delta'] += int(delta > 0)
            out, pos = [], 0
            for block in old[:j]+[[0]*v]+old[j:]:
                out.append(y[pos:pos+len(block)])
                pos += len(block)
            assert pos == len(y)
        if audit:
            check(w, out, t, c, stats)
        return out

    result = rec(word, cut)
    if audit:
        for j, (i, signed) in enumerate(word):
            half = word[:j] if signed > 0 else word[j+1:]
            beta = peak(tuple((k, x) for k, x in half if k > i))
            s = abs(signed)
            assert len(result[j]) == max(0, min(s, t, t+s-1-beta))
        check(word, result, t, cut, stats)
    return result


def tests():
    stats = Counter()
    for n in range(1, 5):
        for perm in permutations(range(1, n+1)):
            for signs in product((-2, -1, 1, 2), repeat=n):
                w = tuple(zip(perm, signs))
                for t in range(1, 5):
                    for cut in range(n+1):
                        reorient(w, t, cut, stats, True)
                        stats['small'] += 1
    rng = Random(807113)
    for _ in range(7000):
        n = rng.randint(1, 12)
        w = tuple((i, rng.choice((-1, 1))*rng.randint(1, rng.choice((1, 2, 4, 8))))
                  for i in rng.sample(range(1, n+1), n))
        t = rng.randint(1, 10)
        c = rng.randint(0, n)
        reorient(w, t, c, stats, True)
        stats['random'] += 1
    print(dict(sorted(stats.items())))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--test', action='store_true')
    if parser.parse_args().test:
        tests()
    demo = ((3, -2), (1, 2), (2, 3), (4, -2))
    print('example', demo, 't = 3, cut = 0', reorient(demo, 3, audit=True))
