"""Integer-coordinate checks for the two examples in 双向长链与混合秩.md."""
from itertools import combinations

QUIET = (152, 121, 77, 58, -15, 18, -9, -152, -62, 152)
MIDDLE = (25, -27, 26, -14, 14, 0, 0, -30, 23, -15, 34, 39)


def turn(y, i, j, k):
    area = (j-i)*(y[k]-y[i])-(k-i)*(y[j]-y[i])
    assert area
    return 1 if area > 0 else -1


def hull(y, indices):
    def half(order):
        row = []
        for k in order:
            while len(row) > 1 and turn(y, row[-2], row[-1], k) < 0:
                row.pop()
            row.append(k)
        return len(row) - 1
    return half(indices) + half(reversed(indices))


def records(y):
    v = range(len(y))
    for pts in combinations(v, 3):
        turn(y, *pts)
    assert not any(hull(y, p) == 7 for p in combinations(v, 7))
    assert any(hull(y, p) == 6 for p in combinations(v, 6))
    def chains(m):
        for p in combinations(v, m):
            colors = {turn(y, *p[k:k+3]) for k in range(m-2)}
            if len(colors) == 1:
                yield p, colors.pop()
    assert not any(chains(6))
    return list(chains(4)), list(chains(5))


def main():
    short, full = records(QUIET)
    assert not any(p[0] < 2 for p, c in full)
    assert ((2, 4, 7, 8, 9), 1) in full and ((2, 3, 5, 6, 7), -1) in full
    assert {c for p, c in short if p[:2] == (0, 1)} == {-1, 1}
    print('Two quiet points and a common start on 10 points.')
    short, full = records(MIDDLE)
    assert {c for p, c in short if p[-1] == 5} == {-1, 1}
    assert {c for p, c in short if p[0] == 6} == {-1, 1}
    assert all(p[0] <= 5 < p[-1] for p, c in full)
    assert not any((5, 6) in (p[:2], p[-2:]) for p, c in short)
    assert {turn(MIDDLE, i, 5, 6) for i in range(5)} == {-1, 1}
    assert {turn(MIDDLE, 5, 6, j) for j in range(7, 12)} == {-1, 1}
    print('Both sides of a middle edge block extension on 12 points.')


if __name__ == '__main__':
    main()
