# SPDX-License-Identifier: Apache-2.0
"""Recompute the finite inequalities in PROOF.md with exact rational arithmetic."""

from fractions import Fraction as Q
from functools import lru_cache

from spectrum import ERR, S, PI_LO, PI_HI, budgets, require, sample

T = Q("5.79507613599418653783926585461508879279072494483829")
X = Q("4.40305399346571314814660148898799410751304960853274")
C = Q("5.049578530471845788237787452996655243116044449")
A = Q("0.803665383655303094080832053260491862098304619")
WIDTH = Q(1, 10**45)
R = Q(1, 1000)
LEVEL = Q("0.80366525")
G = Q(1, 10**47)
MU = Q(1, 4)


class Box:
    """Closed real interval. Exact Fraction endpoints throughout."""
    def __init__(self, lo, hi=None):
        self.lo = Q(lo)
        self.hi = Q(hi) if hi is not None else self.lo
        require(self.lo <= self.hi, "inverted interval")

    def __add__(self, other):
        return Box(self.lo+other.lo, self.hi+other.hi)

    def __neg__(self):
        return Box(-self.hi, -self.lo)

    def __sub__(self, other):
        return self + (-other)

    def __mul__(self, other):
        pairs = [a*b for a in (self.lo, self.hi) for b in (other.lo, other.hi)]
        return Box(min(pairs), max(pairs))

    def __truediv__(self, other):
        require(other.lo > 0, "denominator not positive")
        return self * Box(1/other.hi, 1/other.lo)

    def norm(self):
        return max(abs(self.lo), abs(self.hi))


def tail():
    cutoff = Q("4.93")
    # Upward rational proxies for sqrt(2π), 20^(-1/6), (4/5)^(-1/3).
    p, q, r = Q("2.507"), Q(".607"), Q("1.078")
    u, v = Q("1.075"), Q("1.292")
    require(p*p > 2*PI_HI and 20*q**6 > 1 and 4*r**3 > 5, "tail proxies")
    require(3*u**4 > 4 and 9*v**4 > 25, "Nicholson factors")
    require((2*u+1)*p*q < cutoff, "small order tail")
    require(2*p*v*q + 4*q**4 < cutoff, "middle order tail")
    require(2*PI_HI*Q(".676")*r + Q(5, 2)*q**4 < cutoff, "large order tail")
    require(6*3 < cutoff*(24-20) and 20 < 3**3, "large frequency")
    require((2*PI_HI)**3 < 2*5**3, "small time")
    require((2*PI_HI)**3 < 4*cutoff**3, "integer small time")
    require(5 < 2*PI_LO*LEVEL and 5 < C and LEVEL < A, "barriers")


def jet(radius):
    # F_t = i*(F(x+1)+F(x-1))/2. Differentiate once more for F_tt.
    def pair(h, q=0):
        return sample(T, X+h, q)

    def shift(q):
        (a, b), (c, d) = pair(-1, q), pair(1, q)
        return Q(-b-d, 2), Q(a+c, 2)

    def widen(z, q):
        e = ERR+radius*(PI_HI**q/(q+1) + PI_HI**(q+1)/(q+2))
        return tuple(Box(y/(S*S)-e, y/(S*S)+e) for y in map(Q, z))

    tt = tuple(Q(-a-2*b-c, 4) for a, b, c in zip(pair(-2), pair(0), pair(2)))
    f = widen(pair(0), 0)
    ft, fx = widen(shift(0), 0), widen(pair(0, 1), 1)
    ftt, ftx, fxx = widen(tt, 0), widen(shift(1), 1), widen(pair(0, 2), 2)

    def dot(z, w):
        return z[0]*w[0] + z[1]*w[1]

    t = Box(T-radius, T+radius)
    a = dot(f, f)
    b, c = dot(f, ft), dot(f, fx)

    def h(p, q, pq, i, j):
        return (dot(p, q)+dot(f, pq))/a - Box(2)*i*j/(a*a)

    grad = (b/a + Box(1)/(Box(3)*t), c/a)
    hess = (h(ft, ft, ftt, b, b) - Box(1)/(Box(3)*t*t),
            h(ft, fx, ftx, b, c), h(fx, fx, fxx, c, c))
    return a, grad, hess


def local():
    require(1 < T-R < T+R < 20 and 0 < X-R < X+R < 24, "peak box")
    a, (b, c), _ = jet(Q(0))
    require(b.norm()**2 + c.norm()**2 < G**2, "center gradient")
    _, _, (tt, tx, xx) = jet(R)
    require(tt.hi < -MU and (-MU-tt.hi)*(-MU-xx.hi) > tx.norm()**2,
            "Hessian curvature")
    require(G/MU < R, "location")
    # exp(y) <= 1/(1-y) and sup(log score) - log score(center) <= y.
    y = G**2 / (2*MU)
    require(0 < y < 1 and a.lo > 0, "positive score")
    for low, scale in [(A, Box(1)), (C, Box(2*PI_LO, 2*PI_HI))]:
        require(low > 0 and low**6 < T**2 * a.lo**3 * scale.lo**6, "lower score")
        require(T**2 * a.hi**3 * scale.hi**6 < ((low+WIDTH)*(1-y))**6,
                "upper score")
    # The following outward summaries are checked independently of display rounding.
    require(tt.hi < -Q(".40") and xx.hi < -Q("1.90") and tx.norm() < Q(".30"),
            "Hessian summary")


@lru_cache(maxsize=60000)
def power(t, x):
    re, im = sample(t, x)
    return (re*re + im*im)**3 * t.numerator**2, t.denominator**2


def cover(start=4):
    """Tile [1/2,20] x [0,24] by closed squares, halving survivors."""
    require(start in (4, 6, 8), "invalid start")
    d = start
    cells = [(j, k) for j in range(d//2, 20*d) for k in range(24*d)]
    inside = 0
    history = []
    while cells:
        require(d <= 2**18, "unresolved cells")
        children = []
        removed = kept = 0
        # Globally |(t^(1/3)F)_tt| <= 49/6, |(...)_xx| <= 10.
        barrier = LEVEL - Q(109, 48*d*d) - 6*ERR
        require(barrier > 0, "grid too coarse")
        bound = (barrier.numerator*S*S)**6
        factor = barrier.denominator**6
        times = {j: Q(j, d) for m, _ in cells for j in (m, m+1)}
        freqs = {k: Q(k, d) for _, n in cells for k in (n, n+1)}
        decisions = {}

        def below(j, k):
            if (j, k) not in decisions:
                num, den = power(times[j], freqs[k])
                decisions[j, k] = num*factor < den*bound
            return decisions[j, k]

        for j, k in cells:
            if (below(j, k) and below(j, k+1) and below(j+1, k)
                    and below(j+1, k+1)):
                removed += 1
            elif (T-R <= times[j] and times[j+1] <= T+R
                  and X-R <= freqs[k] and freqs[k+1] <= X+R):
                kept += 1
            else:
                children.extend((2*j+u, 2*k+v) for u in (0, 1) for v in (0, 1))
        require(4*(len(cells)-removed-kept) == len(children), "coverage accounting")
        history.append((d, len(cells), removed, kept, len(children)//4))
        inside += kept
        cells = children
        d *= 2
    require(inside > 0 and sum(Q(a+b, d*d) for d, _, a, b, _ in history) == 468,
            "area or peak containment failure")
    return history


if __name__ == "__main__":
    budgets()
    tail()
    local()
    print("Analytic cutoffs, local curvature, gradient and scores passed.")
    print("denominator  cells  excluded  inside  split")
    for row in cover():
        print("%11d %6d %9d %7d %6d" % row)
    print("Distinct vertices:", power.cache_info().misses)
    print("PASS. See PROOF.md for hypotheses, analytic steps and interval endpoints.")
