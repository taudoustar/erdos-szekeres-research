"""Exact 11-point counterexample to dropping a co-endpoint condition in Shortcut."""
from itertools import combinations as choose

X = [0, 1, 6, 7, 11, 13, 22, 23, 25, 29, 34]
Y = [236, 267, 208, -39, 228, -275, 135, 181, 272, 216, 274]
P = range(len(X))
C = "3223222222 212122222 13122222 3133333 111222 33333 3322 222 11 2"
U = "4112122434 112122334 14122434 4233434 122434 34434 4434 434 34 4"
CUPS = [(0, 2, 6, 9, 10), (2, 3, 5, 6, 7)]
CAPS = [(0, 1, 4, 7), (2, 4, 8, 10)]


def turn(a, b, c):
    v = (X[b] - X[a]) * (Y[c] - Y[a]) - (Y[b] - Y[a]) * (X[c] - X[a])
    assert v != 0
    return 1 if v > 0 else -1


def convex(t):
    return all(any(all(turn(a, b, c) > 0 for c in t if c != a and c != b)
                   for b in t if a != b) for a in t)


def chain(t, z):
    return all(turn(*tri) == z for tri in choose(t, 3))


def table(rows, top):
    s = list(map(int, "".join(rows.split())))
    assert len(s) == len(P) * (len(P) - 1) // 2 and set(s) == set(range(1, top + 1))
    a = dict(zip(choose(P, 2), s))
    for i, j, k in choose(P, 3):
        u, v, w = a[i, j], a[i, k], a[j, k]
        assert min(u, w) <= v <= max(u, w)
    return a


def check():
    assert len(Y) == len(X) and all(a < b for a, b in zip(X, X[1:]))
    c, u = table(C, 3), table(U, 4)
    for a, b, d in choose(P, 3):
        if turn(a, b, d) == 1:
            assert u[a, b] < u[b, d]
        else:
            assert c[a, b] > c[b, d]
    assert not any(convex(s) for s in choose(P, 7))
    assert any(convex(s) for s in choose(P, 6))
    assert not any(chain(s, 1) for s in choose(P, 6))
    assert not any(chain(s, -1) for s in choose(P, 5))
    up = {(s[0], s[-1]) for s in choose(P, 5) if chain(s, 1)}
    down = {(s[0], s[-1]) for s in choose(P, 4) if chain(s, -1)}
    assert not (up & down)
    assert chain((0, 2, 6, 7), 1) and chain((2, 3, 5, 10), 1)
    for s in CUPS + CAPS:
        assert chain(s, 1 if s in CUPS else -1)
        colors = [c[e] for e in zip(s, s[1:])]
        levels = [u[e] for e in zip(s, s[1:])]
        if s in CUPS:
            assert levels == [1, 2, 3, 4] and colors == sorted(colors)
        else:
            assert colors == [3, 2, 1] and levels == sorted(levels, reverse=True)
        print(s, colors, levels)
    assert {(s[0], s[-1]) for s in CUPS} == {(0, 10), (2, 7)}
    assert {(s[0], s[-1]) for s in CAPS} == {(0, 7), (2, 10)}
    print("checked cycle L0 -> R10 -> L2 -> R7 -> L0")


if __name__ == "__main__":
    check()
