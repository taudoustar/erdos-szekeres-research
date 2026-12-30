"""Unbounded width-four check for the angular block model, Python 3.10+.

python -B arc_four.py --check  # needs z3-solver, no limit on M or lengths
python -B arc_four.py --test   # explicit realizable transitions, standard library

No use of floating point, solver timeouts, or a bound on the number of
blocks. Six prefix positions suffice for a contradiction. See 圆弧上的六次分割.md.
"""
from argparse import ArgumentParser
from collections import Counter
from functools import lru_cache
from random import Random

DEPTH = 6
WIDTH = 4


def B(r):
    if isinstance(r, int):
        return (r * (r + 1) // 2) if r < 4 else 4*r - 6
    from z3 import If
    return If(r == 0, 0, If(r == 1, 1, If(r == 2, 3, 4*r-6)))


def both(*args):
    if isinstance(args[0], bool):
        return all(args)
    from z3 import And
    return And(*args)


def either(*args):
    if isinstance(args[0], bool):
        return any(args)
    from z3 import Or
    return Or(*args)


def conditions(k, b, sign, m, x, v, mass, rank, failure=True):
    """Conditions when the (k+1)-st direction is in old gap b.

    New gap 0 starts at the new direction. Half sign is the G side.
    rank(h,i,d) covers d+1 gaps starting at gap i after h cuts.
    Endpoints have already been removed. All gap numbers are cyclic.
    """
    h, n = k+1, 2*(k+1)
    yield from (v >= 1, v <= WIDTH, x >= v, x <= m)

    def parent(q):
        # Unwrapped numbering. Both split gaps have two children.
        return b + q - q//h

    def index(q):
        return parent(q) % (2*k)

    if k:
        for i in range(2*k):
            descendants = sum(mass(h, j) for j in range(n) if index(j) == i)
            yield mass(k, i) == descendants + (v if i == b else 0)
        # The new row is first in every old arc containing it.
        for offset in range(k):
            start = (b - offset) % (2*k)
            for d in range(offset, k):
                r = rank(k, start, d)
                yield x <= r
                w = sum(mass(k, j % (2*k)) for j in range(start, start+d+1))
                yield either(w < B(r), both(x == r, either(v == WIDTH, v == r)))
    elif failure:
        yield mass(1, 0) + mass(1, 1) + v >= B(m) + 1

    for i in range(n):
        side = i//h
        good = side == sign
        yield mass(h, i) >= 0
        yield rank(h, i, 0) >= 0
        yield (rank(h, i, 0) > 0) == (mass(h, i) > 0)
        w, singles = 0, []
        for d in range(h):
            end, r = i+d, rank(h, i, d)
            if d:
                yield r >= rank(h, i, d-1)
                yield r >= rank(h, (i+1) % n, d-1)
            if k:
                span = parent(end) - parent(i)
                if span < k:
                    yield r <= rank(k, index(i), span)
            if end//h == side:
                # A whole new half-circle.
                if d == k:
                    if good:
                        yield r <= m-1
                        yield r <= x+WIDTH-v-1
                    else:
                        yield r <= m-x
                # An arc abutting the inserted direction, inside an old arc.
                span = n-1-i if side else end
                if span < k and (i == 0 or end == n-1):
                    old = rank(k, index(i) if side else b, span)
                    if good:
                        yield r <= old-1
                    else:
                        yield either(r == 0, r+x+1 <= old)
            w += mass(h, end % n)
            singles.append(rank(h, end % n, 0))
            yield w <= B(r)
            if d:
                yield either(w < B(r), *(a == r for a in singles))


def check():
    import z3
    solver = z3.SolverFor("QF_LIA")
    m = z3.Int("M")
    x = z3.IntVector("x", DEPTH)
    v = z3.IntVector("v", DEPTH)
    solver.add(m >= 9)
    live, trials = Counter(), Counter()

    @lru_cache(None)
    def mass(k, i):
        return z3.Int(f"w_{k}_{i}")

    @lru_cache(None)
    def rank(k, i, d):
        return z3.Int(f"r_{k}_{i}_{d}")

    def visit(path):
        k = len(path)
        live[k] += 1
        if k == DEPTH:
            raise RuntimeError(f"unresolved prefix {path}\n{solver.model()}")
        for b in range(2*k if k else 1):
            for sign in range(2 if k else 1):
                trials[k] += 1
                solver.push()
                solver.add(*conditions(k, b, sign, m, x[k], v[k], mass, rank))
                result = solver.check()
                if result == z3.sat:
                    visit(path + ((b, sign),))
                elif result != z3.unsat:
                    raise RuntimeError(solver.reason_unknown())
                solver.pop()
                if k == 1:
                    print("checked second cut", b, sign, flush=True)

    visit(())
    print("Z3", z3.get_version_string())
    print("prefixes by length", [live[i] for i in range(DEPTH+1)])
    print("trials by new length", [trials[i] for i in range(DEPTH)])
    print("no surviving prefix of length", DEPTH)


def test(count=1000):
    """Apply the same tests to actual ranks, omitting just the failure claim."""
    rng = Random(446)
    seen = set()
    for _ in range(count):
        n = rng.randrange(DEPTH, 17)
        rays = [a+n*rng.randrange(2) for a in rng.sample(range(n), n)]
        sign = [0] + [rng.randrange(2) for _ in range(n-1)]
        after = [set(range(i+1, n)) for i in range(n)]
        G = [{j for j in after[i] if ((rays[j]-rays[i]) % (2*n))//n == sign[i]}
             for i in range(n)]
        size, v = [0]*n, [0]*n

        @lru_cache(None)
        def rho(S):
            if not S:
                return 0
            i = min(S)
            rest = S-{i}
            F = rest-G[i]
            return max(rho(rest), 1+rho(rest & G[i]),
                       size[i]+int(bool(F))+rho(F))

        # Construct from latest to earliest. Every contribution is positive.
        m = 9
        for i in reversed(range(n)):
            p = rho(frozenset(G[i])) + rng.randrange(2)
            size[i] = max(1, p-2) + rng.randrange(4)
            p = max(p, size[i]-1)
            v[i] = min(size[i], 3+size[i]-p)
            m = max(m, p+1, size[i]+rho(frozenset(after[i]-G[i])))

        gaps = {}
        for h in range(1, DEPTH+1):
            y = rays[h-1]
            ends = sorted((a-y+d) % (2*n) for a in rays[:h] for d in (0, n))
            ends.append(2*n)
            gaps[h] = [frozenset(j for j in range(h, n)
                                 if a < (rays[j]-y) % (2*n) < b)
                       for a, b in zip(ends, ends[1:])]

        def mass(h, i):
            return sum(v[j] for j in gaps[h][i])

        def rank(h, i, d):
            return rho(frozenset().union(
                *(gaps[h][j % (2*h)] for j in range(i, i+d+1))))

        for k in range(DEPTH):
            b = next(i for i, S in enumerate(gaps[k]) if k in S) if k else 0
            seen.add((k, b, sign[k]))
            for j, valid in enumerate(conditions(k, b, sign[k], m, size[k],
                                                 v[k], mass, rank, False)):
                if not valid:
                    raise AssertionError((k, b, sign[k], j, rays, sign, size))
    if len(seen) != 1+sum(4*k for k in range(1, DEPTH)):
        raise AssertionError("transition test lacked coverage")
    print(count*DEPTH, "transitions,", len(seen), "position and side types")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    parser.add_argument("--test", action="store_true")
    args = parser.parse_args()
    if args.test:
        test()
    if args.check:
        check()
    if not args.test and not args.check:
        parser.print_help()
