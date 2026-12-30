"""Integer realizations of prescribed blocks in 区间秩与外代数.md.

python -B wedge_points.py --test
python -B wedge_points.py --save wedge_mixed.csv
"""
from argparse import ArgumentParser
from csv import writer
from itertools import combinations, product
from random import Random

from cluster_half import usable
from cluster_root import chain
from convex_check import max_convex, turn
from interval_wedge import EXAMPLE, peak, totals, trace
from rotation_balls import C, attain


def signs(clusters, order, eps):
    """Check all orientation assumptions in Section 1, without computing a hull."""
    earlier = list(clusters[0])
    for i in range(1, len(clusters)):
        group = clusters[i]
        if not all(turn(x, y, z) > 0 for x, y in combinations(group, 2) for z in earlier):
            return False
        for j in range(i+1, len(clusters)):
            side = order[j]-order[i]
            if not all(side*turn(z, x, y) > 0
                       for z, x, y in product(earlier, group, clusters[j])):
                return False
            if not all(side*eps[i]*turn(x, y, z) > 0
                       for x, y in combinations(group, 2) for z in clusters[j]):
                return False
        earlier.extend(group)
    return all(x > 0 for x, y in earlier[1:])


def construct(word, m):
    n = len(word)
    assert sorted(t for t, _ in word) == list(range(1, n+1))
    assert peak(word) <= m
    order = {t: j for j, (t, _) in enumerate(word, 1)}
    eps = {t: (1 if w > 0 else -1) for t, w in word}
    data = list(trace(word))
    groups = [attain(m, s-1, m-beta) for s, beta in data]
    offsets = []
    for i, local in enumerate(groups, 1):
        delta = 8*max(abs(y) for _, y in local)+1
        offsets.append([(8*delta*eps[i]*x, (8*eps[i]*order[i]+1)*delta*x+eps[i]*y)
                        for x, y in local])
    base = 64*(n+1)
    scale = 16*(n+1)*(1+max((abs(t) for g in offsets for v in g for t in v), default=0))
    clusters = [[(0, 0)]]
    for i, group in enumerate(offsets, 1):
        z = scale*base**i
        clusters.append([(z+x, z*order[i]+y) for x, y in group])
    assert signs(clusters, order, eps)
    for group, (s, beta) in zip(clusters[1:], data):
        assert len(group) == C(m, s-1, m-beta)
        assert chain(group, 1) == s-1
        assert chain(group, -1) == (m-beta if s > 1 else 0)
    return clusters


def check(word, m):
    clusters = construct(word, m)
    z = sum(clusters, [])
    assert len(z) == 1+sum(cost for cost, _ in totals(word, m))
    assert len(z) <= 2**m
    l = peak(word)
    assert not word or usable(z[1:], z[:1]) == l
    k = len(max_convex(z))
    assert l+1 <= k <= m+1
    return clusters, k


def tests():
    rng = Random(2756)
    cases = mixed = sharp = 0
    for m in range(2, 7):
        for l in range(m+1):
            word = tuple((j, l+1-j) for j in range(l, 0, -1))
            clusters, k = check(word, m)
            if m == l:
                assert len(sum(clusters, [])) == 2**m
            sharp += 1
        done = 0
        while done < 50:
            n = rng.randrange(1, 1+m*(m+1)//2+1)
            order = rng.sample(range(1, n+1), n)
            sizes = rng.choices((1, 1, -1, 2, -2, 3, -3), k=n)
            word = tuple(zip(order, sizes))
            if peak(word) > m:
                continue
            check(word, m)
            done += 1
            cases += 1
            mixed += (min(sizes) < 0 < max(sizes))
    print('sharp layer examples', sharp, 'other tests', cases, 'mixed signs', mixed)


def main():
    if not __debug__:
        raise RuntimeError('assertions are required')
    p = ArgumentParser(description=__doc__)
    p.add_argument('--test', action='store_true')
    p.add_argument('--save')
    args = p.parse_args()
    if args.test:
        tests()
    clusters, k = check(EXAMPLE, 5)
    print('blocks', EXAMPLE, 'sizes including o', list(map(len, clusters)))
    print('total', sum(map(len, clusters)), 'rooted', 1+peak(EXAMPLE), 'global', k)
    if args.save:
        with open(args.save, 'w', encoding='utf-8', newline='') as f:
            w = writer(f, lineterminator='\n')
            w.writerow(('x', 'y'))
            w.writerows(sum(clusters, []))


if __name__ == '__main__':
    main()
