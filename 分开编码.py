"""用初始格点不可比性略去部分边，全程使用整数和有理数。
运行 python 分开编码.py 即可，需同目录的 cyclic_labels.py。
第三例坐标来自 Tarab AI, Localized Erdős–Szekeres inequalities for convex polygons,
https://github.com/tarab-ai/cp-erdos-szekeres-localized （16 点反例表）。
"""
import itertools
from fractions import Fraction
import cyclic_labels as cl
from endpoint_check import POINTS


TARAB = [
    (11664490470, 2717252281893),
    (4875695055769, 412827270011),
    (4876897892924, 412919165460),
    (5894227466237, -70263430744),
    (9850212658064, 790512496312),
    (9979585532238, 866956682485),
    (9979633978657, 866985643936),
    (9979637449235, 866950868241),
    (9979814611194, 866965372572),
    (9979887115216, 867008143015),
    (10126119548061, 850546387129),
    (10295130614482, -2165135812206),
    (10295174648073, 831613932317),
    (10355005121499, 900349108228),
    (10355059165868, -2741554645077),
    (28986483162920, 2558139780901),
]


def rotate(points, t):
    """先做行列式为正的仿射变换，再按新横坐标排序。"""
    if t is None:
        return sorted((x, y, i+1) for i, (x, y) in enumerate(points))
    m = 1+max(y for x, y in points)-min(y for x, y in points)
    if len({x for x, y in points}) == len(points):
        m = 1
        e = 0
    else:
        e = 1
    return sorted((2*t.denominator*y-t.numerator*(m*x+e*y), -(m*x+e*y), i+1)
                  for i, (x, y) in enumerate(points))


def verify(points, k, t, a, b):
    rows = rotate(points, t)
    n = len(rows)
    if not (n == len(a) == len(b) and all(0 <= y-x <= k for x, y in zip(a, b))):
        raise ValueError("Bad starting positions.")
    U, D, events = cl.lengths([(x, y) for x, y, _ in rows])
    convex = max(U[i][j]+D[i][j] for i, j in itertools.combinations(range(n), 2))
    if convex != k:
        raise ValueError(("Unexpected convexity", convex))
    allowed = [[(i, j) for i, j in block if (a[i]-a[j])*(b[i]-b[j]) >= 0]
               for block in events]
    used = sum(map(len, allowed))
    words = cl.encode(a, b, k, allowed)
    if len(set(words)) != n or any(len(w) != k or w.count("1") % 2 for w in words):
        raise ValueError("Word check failed.")
    # Reconstruct the entire kth-step segment directly from each parity word.
    # It must visit each forced checkpoint for that point.
    def at(word, time):
        cycles, rem = divmod(time, k)
        x = -word.count('1')//2 + word[:rem].count("1")
        y = rem-x
        if cycles % 2:
            x, y = y, x+k
        return x + (cycles//2)*k, y + (cycles//2)*k
    f, g = list(a), list(b)
    def confirm(i):
        if at(words[i], f[i]+g[i]) != (f[i], g[i]):
            raise ValueError("Missing checkpoint.")
    for i in range(n):
        confirm(i)
    for group in allowed:
        for i, j in group:
            f[j] = max(f[j], f[i]+1)
            g[i] = max(g[i], g[j]+1)
            confirm(i)
            confirm(j)
    for i in range(n):
        if f[i] > b[i] or g[i] > a[i]+k:
            raise ValueError("Exceeded path budget.")
    print(f"{n} points, maximum convex size {k}, {n*(n-1)//2-used} pairs skipped")
    print("id   a   b   code")
    for (_, _, i), x, y, word in zip(rows, a, b, words):
        print(f"{i:2}  {x:2}  {y:2}   {word}")
    return words


if __name__ == "__main__":
    verify([(0,4),(1,4),(2,3),(3,3),(4,5),(5,1)], 4, None,
           [0,1,1,1,2,1], [4,3,3,3,2,3])
    verify(POINTS, 5, Fraction(-331708649, 67225226304),
           [1,1,1,1,1,1,2,1,1,2,1,0,2,2,2],
           [4,4,4,4,4,4,3,4,4,3,4,5,3,3,3])
    verify(TARAB, 5, Fraction(-108128044009606096369351, 5620879379022344200918),
           [0,1,1,2,1,1,1,0,1,0,1,1,2,1,0,0],
           [2,4,3,2,4,3,3,4,3,4,3,3,3,3,4,4])

