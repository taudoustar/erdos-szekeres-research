"""All dimensions, exact counts for the three-cycle, and an extra coordinate.

See 循环阈值的立方界.md. Standard library only. The scores and comparisons are an
abstract model. No configuration of planar points is assumed in this file.
"""
import argparse
from collections import Counter
from itertools import combinations, product
from random import Random


def side(d, h):
    return (h-1)*h**(d-1)+h


def row(x, h):
    """Return the full ordering key, integer scores and deficits."""
    d, t, v, csum, weighted = len(x), 0, 0, 0, 0
    F = []
    for i, y in enumerate(x):
        csum += t
        weighted += i*y
        if i < d-1:
            old = t
            t = (y+t)//h
            v = (y+v)//h if i else 0
            F.append(h*t-old)
    F.insert(0, x[-1]+t-v-h+1)
    return (sum(x), d*csum+(d-1)*weighted, x), tuple(F), tuple(
        x[i-1]-p for i, p in enumerate(F))


def up(x, i):
    return x[:i]+(x[i]+1,)+x[i+1:]


def check(x, h, ct):
    d = len(x)
    key, F, A = row(x, h)
    assert all(0 <= a < h for a in A)
    # Recompute all the carries from a single weighted sum.
    for i in range(1, d):
        q = sum(x[j]*h**j for j in range(i))
        assert A[i] == q//h**(i-1) % h
    q = sum(x[j]*h**j for j in range(d-1))
    assert A[0] == h-1-q//h**(d-1)+(q-x[0])//h**(d-1)
    inc = sorted((*row(up(x, i), h), i) for i in range(d))
    cost = 0
    for l, (k, g, b, i) in enumerate(inc):
        assert k > key and g[i] >= F[i]
        cost += g[i]-F[i]
        for p, v, _, j in inc[:l]:
            assert p[1] < k[1] and v[i] <= g[i]
            if i < j:
                assert all(A[t] == h-1 for t in range(i+1, j+1))
            else:
                assert any(A[t] < h-1 for t in range(j+1, i+1))
            ct['comparisons'] += 1
    assert sum(inc[0][2])+cost >= sum(A)+1
    ct['tests'] += 1


def comp3(x, y, f, g):
    return [i for i in range(3) if x[i]+1 < y[i] or (x[i]+1 == y[i] and f[i] <= g[i])]


def check_pairs(h, ct):
    L = side(3, h)
    arr = sorted(row(x, h) for x in product(range(L), repeat=3))
    for ((_, _, x), f, _), ((_, _, y), g, _) in combinations(arr, 2):
        assert comp3(x, y, f, g)
        ct['pairs'] += 1


def resolutions(theta, A):
    """Check the Boolean equations directly by trying every assignment."""
    return [z for z in product(range(2), repeat=len(A))
            if all(z[i] == (z[i-1]+a <= theta[i]) for i, a in enumerate(A))]


def test_gates(ct):
    for d in range(2, 8):
        for delta in product((-1, 0, 1), repeat=d):
            sol = resolutions(delta, (0,)*d)
            expected = 1 if any(delta) else (0 if d % 2 else 2)
            assert len(sol) == expected
            ct['systems'] += 1


def fixed_count(h, theta):
    u, _, w = theta
    if u == 0:
        return h-w
    if u == h-1:
        return w+1
    return h


def offsets(h, ell):
    N = h*h-h+1
    assert 1 <= ell <= N
    return [min(z, N-ell) for z in range(0, N, ell)]


def rotated(theta, a):
    return theta[a:]+theta[:a]


def layered_counts(h, ell):
    """Enumerate points in one complete collection of layers, with multiplicities."""
    L = h*ell
    ans = Counter()
    for s in offsets(h, ell):
        for a, b, c in product(range(L), repeat=3):
            _, _, errors = row((a+h*s, b, c), h)
            for r in range(3):
                ans[rotated(errors, r)] += 1
    return ans


def check_counts(ct):
    for h in range(2, 6):
        N = h*h-h+1
        L = h*N
        counts = Counter(row(x, h)[2] for x in product(range(L), repeat=3))
        assert len(counts) == h**3 and sum(counts.values()) == L**3
        for theta in product(range(h), repeat=3):
            assert counts[theta] == L*N*fixed_count(h, theta)
            ct['exact_vectors'] += 1
    for h in range(2, 21):
        N = h*h-h+1
        data = [sum(fixed_count(h, rotated(t, r)) for r in range(3))
                for t in product(range(h), repeat=3)]
        assert min(data) == h+2
        assert sum(data) == 3*h*h*N
        for ell in range(1, N+1):
            s = offsets(h, ell)
            assert s[0] == 0 and s[-1]+ell == N and all(
                0 < b-a <= ell for a, b in zip(s, s[1:]))
            assert len(s)*ell < 2*N
            ct['covers'] += 1
    for h, ell in [(2, 1), (2, 2), (2, 3), (3, 4), (3, 7), (4, 5), (4, 13), (5, 8)]:
        L = h*ell
        stack = 3*len(offsets(h, ell))
        counts = layered_counts(h, ell)
        assert sum(counts.values()) == stack*L**3 and len(counts) == h**3
        for theta, k in counts.items():
            exact = L*ell*sum(fixed_count(h, rotated(theta, r)) for r in range(3))
            assert k >= exact >= L*ell*(h+2)
            assert 6*k >= stack*ell**3
            if ell == h*h-h+1:
                assert exact == k
            if L >= stack:
                assert 12*(L//stack)*k >= L*ell**3
            ct['layer_vectors'] += 1


def test_paths(ct):
    for d, h, L, T in [(2, 4, 16, 8), (3, 3, 21, 9), (3, 2, 6, 4), (4, 2, 10, 6)]:
        assert 0 < T < L <= side(d, h)
        base = range(L)
        tab = {x: row(x, h) for x in product(base, repeat=d)}
        B = d*(h-1)
        cost, arrows = {}, {}
        for x, (_, F, _) in tab.items():
            dirs = [i for i in range(d) if x[i]+1 < L]
            cost[x] = sum(tab[up(x, i)][1][i]-F[i] for i in dirs)
            assert cost[x] >= 0
            if len(dirs) == d:
                arrows[x] = min((up(x, i) for i in dirs), key=lambda u: tab[u][0])
        visits = Counter()
        for root in product(range(L-T), repeat=d):
            x = root
            paid = 0
            for _ in range(T):
                visits[x] += 1
                assert all(a <= b < a+T for a, b in zip(root, x))
                paid += cost[x]
                x = arrows[x]
            assert paid >= T-B
            ct['paths'] += 1
        assert max(visits.values()) <= T**d
        assert sum(cost.values()) <= B*L**(d-1)
        assert (L-T)**d*max(0, T-B) <= T**d*B*L**(d-1)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--test', action='store_true')
    parser.add_argument('--h', type=int, help='print the exact distribution extremes for d=3')
    args = parser.parse_args()
    if not __debug__:
        parser.error('Run without -O.')
    if args.h is not None:
        h = args.h
        if h < 2:
            parser.error('--h must be at least 2')
        L = side(3, h)
        N = L//h
        print('L', L, 'min', L*N, 'mean', N**3, 'max', L*L, 'three layers min', L*N*(h+2))
        if not args.test:
            return
    ct, rng = Counter(), Random(4211)
    for d in range(2, 10):
        for h in (1, 2, 3, 4, 5, 10):
            L = side(d, h)
            pts = (product(range(L), repeat=d) if L**d <= 20000 else
                   [tuple(rng.randrange(L) for _ in range(d)) for _ in range(1300)])
            for x in pts:
                check(x, h, ct)
    check_pairs(2, ct)
    for h in (3, 4, 7, 16, 100):
        L = side(3, h)
        for _ in range(1000):
            x = tuple(rng.randrange(L) for _ in range(3))
            y = tuple(max(0, min(L-1, i+rng.randint(-2, 1))) for i in x)
            if x == y:
                continue
            ((_, _, a), f, _), ((_, _, b), g, _) = sorted((row(x, h), row(y, h)))
            assert comp3(a, b, f, g)
            ct['sample_pairs'] += 1
    test_gates(ct)
    test_paths(ct)
    check_counts(ct)
    print('OK', dict(ct))


if __name__ == '__main__':
    main()
