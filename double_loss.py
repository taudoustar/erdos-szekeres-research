"""Integer verification for m=16 in 两项亏损与分簇十八边形.md."""
from math import comb

M = 14
# In each row, t starts at 1. None means there is no width estimate.
SCALE = ((3, 0, 5, 4, None, None, 8),
         (6, 3, 1, 5, 6, 0, 0),
         (1, 5, 3, 3, 3, 4, 2),
         (2, 4, 3, 1, 6, 3, 2),
         (3, 3, 3, 2, 4), (), ())
ALL = [(b, t) for b in range(7) for t in range(1, M-2*b+1)]
KNOWN = [a for a in ALL if a not in ((0, 5), (0, 6))]


def coeff(b, t):
    return SCALE[b][t-1] if t <= len(SCALE[b]) else 3


def value(s, p, b, t):
    return max(0, min(s-b, s+t-1-p)) if p < M-b else 0


def bound(b, t):
    return t*(M-2*b)-comb(t, 2)


def limit(b, t):
    return bound(b, t) - int(t == 1 and b <= 1)


def check():
    assert len(KNOWN) == 54
    assert all(coeff(b, t) >= 0 and (t <= 4 or M-2*b-t <= 7)
               for b, t in KNOWN)
    assert sum(bound(*a) for a in ALL) == comb(17, 4) == 2380
    assert sum(bound(*a) for a in KNOWN) == 2251
    budget = sum(coeff(*a)*limit(*a) for a in KNOWN)
    assert budget == 7046
    slack = {}
    charges = []
    count = 0
    for p in range(M):
        for s in range(1, p+2):
            count += 1
            w = comb(s+1, 2)*(M-p)
            v = {a: value(s, p, *a) for a in ALL}
            assert sum(v.values()) == w
            q = v[0, 6]
            diff = s*int(q > 0)+sum(coeff(*a)*v[a] for a in KNOWN)-3*w
            assert diff >= 0
            if diff:
                slack[s, p] = diff
            if q:
                charges.append(s*(M-1-p)+diff)
    assert min(charges) == 9
    print(count, "types,", len(KNOWN), "known widths,", len(charges),
          "possible first rows, minimum charge", min(charges))
    print("positive remainders", slack)
    lhs = budget + comb(M+1, 2) - min(charges)
    assert lhs == 3*2381-1
    print("3 W <=", lhs, "so W <=", lhs//3)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Use ordinary Python without -O")
    check()
