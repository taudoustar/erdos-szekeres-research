"""Integer certificate for the quadratic term at m=15. Standard library only."""
from math import comb

M = 13
WIDTHS = [(b, t) for b in range(7) for t in range(1, M-2*b+1)]
KNOWN = [pair for pair in WIDTHS if pair != (0, 5)]
CHANGE = {(0, 6): 12,
          (1, 4): 12, (1, 5): -5, (1, 6): -7,
          (2, 3): 1, (2, 4): -6, (2, 5): 8, (2, 6): -3,
          (3, 3): -1, (3, 4): -1, (3, 5): 4, (3, 6): -2,
          (4, 4): -1, (4, 5): 1}


def value(s, p, b, t):
    return max(0, min(s-b, s+t-1-p)) if p < M-b else 0


def bound(b, t):
    return t*(M-2*b) - comb(t, 2)


def check():
    rows = [(s, p) for p in range(M) for s in range(1, p+2)]
    assert all((t <= 4 or M-2*b-t <= 7) for b, t in KNOWN)
    assert set(CHANGE) <= set(KNOWN) and min(CHANGE.values()) >= -7
    assert sum(bound(*a) for a in WIDTHS) == comb(M+3, 4) == 1820
    assert bound(0, 5) == 55
    assert 91 + sum(k*bound(*a) for a, k in CHANGE.items()) - 13*55 == 20
    slack = {}
    charges = []
    for s, p in rows:
        v = {a: value(s, p, *a) for a in WIDTHS}
        assert sum(v.values()) == comb(s+1, 2)*(M-p)
        q = v[0, 5]
        diff = s*(q > 0) + sum(k*v[a] for a, k in CHANGE.items()) - 13*q
        assert diff >= 0
        if diff:
            slack[s, p] = diff
        if q:
            assert s*(M-1-p)+diff >= 8
            charges.append(s*(M-1-p)+diff)
    print(len(rows), "types,", len(KNOWN), "known bounds,", len(charges),
          "possible first rows, minimum charge", min(charges))
    print("positive remainders", slack)
    print("7 W + 6 V <= ", 7*1820 + 6*55 + 20 - min(charges), sep="")
    assert 7*1821 + 6*56 > 7*1820 + 6*55 + 20 - min(charges)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Use ordinary Python without -O")
    check()
