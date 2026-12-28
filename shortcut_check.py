"""Exact checks of two ten-point examples for Shortcut.lean (Python stdlib)."""
from itertools import combinations as choose

THREE = [-61, -60, 61, -36, -42, -11, 3, -58, -58, -61]
CYCLE = [-104, -92, -33, 32, 104, -89, -90, -103, -104, -98]


def analyze(y):
    n = len(y)
    sign = {}
    for a, b, c in choose(range(n), 3):
        turn = (b - a) * (y[c] - y[a]) - (c - a) * (y[b] - y[a])
        assert turn
        sign[a, b, c] = (turn > 0)

    def convex(t):
        # Each point must admit a supporting line through some other point.
        def side(i, j, k):
            return (j - i) * (y[k] - y[i]) > (k - i) * (y[j] - y[i])
        return all(any(all(side(i, j, k) for k in t if k != i and k != j)
                       for j in t if i != j) for i in t)

    assert not any(convex(t) for t in choose(range(n), 7))
    assert any(convex(t) for t in choose(range(n), 6))
    arrows = {}
    for k in (5, 6):
        for t in choose(range(n), k):
            turns = {sign[u] for u in choose(t, 3)}
            if len(turns) > 1:
                continue
            assert k == 5, t
            a, b = t[0], t[-1]
            key = (a, b) if turns.pop() else (b, a)
            arrows.setdefault(key, t)
    return arrows


if __name__ == "__main__":
    path = analyze(THREE)
    assert (2, 6) not in path
    assert set(path) == {(0, 6), (9, 0), (2, 8), (2, 9)}
    tri = analyze(CYCLE)
    for name, arrows, walk in (("three steps", path, (2, 9, 0, 6)),
                               ("identified copies", tri, (0, 4, 9, 0))):
        print(name, walk)
        for a, b in zip(walk, walk[1:]):
            print("cup" if a < b else "cap", arrows[a, b])

