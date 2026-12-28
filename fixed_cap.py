"""Finite bounds in 固定帽长的前两项.md and the two three-coordinate refinements.

Use Python 3.10+ with assertions enabled. The threshold search uses integers.
Only --test needs fixed_cap_check.py, also in this directory.
"""
from argparse import ArgumentParser
from dataclasses import dataclass
from math import comb, isqrt


def extra(a):
    return (a+1)*(a+2)//2


def lower(m, d, q):
    return sum(comb(m+d-q-2, j) for j in range(d-q-1, d+1))


@dataclass(frozen=True)
class Budget:
    m: int
    d: int
    q: int
    r: int
    H: int
    K: int
    base: int
    walls: int
    ends: int
    repeated: int
    blind: int
    random: int

    @property
    def error(self):
        return self.walls+self.ends+self.repeated+self.blind+self.random

    @property
    def bound(self):
        return self.base+self.error

    @property
    def target(self):
        return lower(self.m, self.d, self.q)

    @property
    def ordinary(self):
        return comb(self.m+self.d-1, self.d)

    def check(self):
        m, d, q, r, H = self.m, self.d, self.q, self.r, self.H
        # Literal expansion of Blocks.limit. The Boolean term is the Lean ceiling.
        R, W = comb(m+d-3, d-2), comb(m+d-1, d)
        w = (m-q)//r + int((m-q) % r != 0)
        assert self.K == w
        rhs = (comb(m+d-q-1,d) + comb(d,2)*((r+1)*(q*((r+1)*(q*R))))
               + 2*((d-1)*(r*(q*R))) + (d-2)*(w*(q*R))
               + r*(extra(H+q*r)*comb(m-q,d-2))
               + W*(2*comb(d,3))//((H+1)*((H+1)*(H+1))))
        assert self.target <= self.bound == rhs
        assert self.target <= W == self.ordinary


def estimate(m, d, q, r, H):
    if not (d >= 3 and 1 <= q < d <= r+1 and 0 <= H and q*r <= m-q):
        raise ValueError("need d>=3, 1<=q<d, r>=d-1, H>=0 and q*r<=m-q")
    K = (m-q+r-1)//r
    R, W = comb(m+d-3, d-2), comb(m+d-1, d)
    val = Budget(m, d, q, r, H, K, comb(m+d-q-1,d),
                 comb(d,2)*q*q*(r+1)**2*R, 2*q*(d-1)*r*R,
                 r*extra(H+q*r)*comb(m-q,d-2), q*(d-2)*K*R,
                 2*comb(d,3)*W//(H+1)**3)
    val.check()
    return val


def tune_H(m, d, q, r):
    """Find a minimizing integer H at fixed r, before or after taking the floor."""
    A = r * comb(m-q,d-2)
    B = 2 * comb(d,3) * comb(m+d-1,d)

    def rising(h):
        # Sign of f(h+1)-f(h) for A*D(h+qr)+B/(h+1)^3, before flooring.
        t = h+1
        return A*(h+q*r+2)*t**3*(t+1)**3 >= B*((t+1)**3-t**3)

    lo, hi = -1, 1
    while not rising(hi):
        hi *= 2
    while hi-lo > 1:
        mid = (lo+hi)//2
        if rising(mid):
            hi = mid
        else:
            lo = mid
    return hi


def sample_r(m, d, q):
    """Small deterministic search over r. No global optimality claim for r."""
    hi = (m-q)//q
    if hi < d-1:
        raise ValueError("m is too small for the selected d,q")
    choices = {hi}
    r = d-1
    while r <= hi:
        choices.add(r)
        r += max(1, r//10)
    def value(t):
        return estimate(m,d,q,t,tune_H(m,d,q,t))
    best = min(map(value,choices), key=lambda z:z.error)
    l, u = max(d-1, best.r*9//10), min(hi, (best.r*11+9)//10)
    near = range(l,u+1,max(1,(u-l)//100))
    return min([best]+list(map(value,near)), key=lambda z:z.error)


def three(m, q, r):
    """Explicit bounds in the three-layer notes, using the priority order."""
    if not (q in (1,2) and r>=2 and q*r<=m-q):
        raise ValueError("need q in {1,2}, r>=2, q*r<=m-q")
    w, z = divmod(m-q,r)
    K = q+w+int(z>0)
    leftover = q*((r-z)*comb(w-q+1,2)+z*comb(w-q+2,2))
    choice = 2*m*r+3*m*K+4*r*K*K if q==1 else 4*m*r+8*m*K+8*r*K*K
    answer = (comb(m+2-q,3) + choice + 3*q*q*(r+1)**2*m
              + (r-1)*(m-q)*extra(q*r) + leftover)
    assert answer>=lower(m,3,q)
    return answer


def table():
    print("d m r H savings_in_units_of_C(m,d-1)")
    for d in (3,4,5,6,10):
        for m in (10**8,10**12,10**16,10**20,10**24):
            b = sample_r(m,d,d-1)
            print(d,m,b.r,b.H,round((b.ordinary-b.bound)/comb(m,d-1),6))


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument("--m", type=int)
    p.add_argument("--d", type=int, default=4)
    p.add_argument("--q", type=int)
    p.add_argument("--r", type=int)
    p.add_argument("--H", type=int)
    p.add_argument("--test", action="store_true")
    arg = p.parse_args()
    if arg.test:
        from fixed_cap_check import test
        test()
        return
    if arg.m is None:
        table()
        return
    m, d = arg.m, arg.d
    q = d-1 if arg.q is None else arg.q
    if not (d>=3 and 1<=q<d and m>=q*d):
        p.error("require d>=3, 1<=q<d, m>=q*d")
    if arg.r is None and arg.H is not None:
        p.error("when setting --H please give --r as well")
    if arg.r is not None and not d-1<=arg.r<=(m-q)//q:
        p.error("require d-1<=r<=(m-q)//q")
    if arg.r is None:
        b = sample_r(m,d,q)
    else:
        h = arg.H if arg.H is not None else tune_H(m,d,q,arg.r)
        b = estimate(m,d,q,arg.r,h)
    print(b)
    print("conjectured and attained lower bound", b.target)
    print("cup-cap upper bound", b.ordinary)
    print("inequality (2)", b.bound)
    if d==3:
        r = min((m-q)//q, max(2,isqrt(isqrt(m))))
        print("three-layer refinement, r =", r, three(m,q,r))


if __name__ == "__main__":
    main()
