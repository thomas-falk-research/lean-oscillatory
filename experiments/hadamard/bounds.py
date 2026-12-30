# SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>
#
# SPDX-License-Identifier: Apache-2.0
"""Rational checks for the large-time estimates in SHARP.md."""

from fractions import Fraction as Q
from math import factorial, isqrt

PI = Q("3.1415926")
PI_HI = Q("3.1415927")
GRID = 10**12


def require(ok, label):
    if not ok:
        raise ArithmeticError(label)


def root(x, upper=False):
    """Lower or upper bound for sqrt(x)."""
    return Q(isqrt(x * GRID**2 // 1) + int(upper), GRID)


def exp_sum(x, n):
    return sum(Q(x**j, factorial(j)) for j in range(n + 1))


def exp_hi(x):
    require(0 <= x <= 4, "exp range")
    return exp_sum(x, 24) + 2 * Q(x**25, factorial(25))


def small_angles():
    def atan_sum(n, last):
        return sum(Q((-1)**j, n**(2*j+1) * (2*j+1)) for j in range(last + 1))

    lo = 16 * atan_sum(5, 9) - 4 * atan_sum(239, 8)
    hi = 16 * atan_sum(5, 8) - 4 * atan_sum(239, 9)
    require(PI < lo < hi < PI_HI, "Machin")
    for x, bound in ((Q(".08"), Q(".0801")), (Q(".16"), Q(".161"))):
        require((exp_hi(x)-1/exp_hi(x))/2 < bound, "sinh")
    s = Q(".0801")
    require(Q(".161") < Q(".164")*(1-s*s), "argument")
    require(1+s*s < Q("1.008") and 2 < Q("1.43")**2*(1-s*s), "strip")
    loss = 1 - Q(".123")**2/2 - s*Q(".246")
    require(loss > 0 and loss**2 > Q(".96")**2*(1+s*s)**3, "damping")
    require(Q(".96")**2*9 > 8, "one third")
    require((1+s*s)/root(2)/12 < Q(".06"), "vertical")
    require((1-Q(".504")/4)*(1+Q(".28")/4)**2 > 1, "weight")
    require(Q(2, 45)*Q(56, 55) < Q(".047"), "sine remainder")
    poly = Q(7, 24) + Q(11, 48)/4 + Q(1, 48)/16 + Q(".047")*Q("1.13")/4
    require(poly < Q(".365"), "numerator")
    require(Q(".252")/Q("1.74") < Q(".15"), "square")
    require(root(Q(".85"))+1-Q(1, 16) > Q("1.77"), "branch")
    require(poly/(Q("1.74")*Q("1.77")*5*root(2)) < Q(".017"), "phase")


def initial(j):
    """Bounds for y(0) or y'(0) from the two rays."""
    def term(n):
        return Q((-1)**n * 4**(3*n+j+1), 3**n * factorial(n) * (3*n+j+1))

    low = sum(term(n) for n in range(104))
    tail = Q(4**j, 16)/exp_sum(Q(64, 3), 60)
    require(low > 0, "positive initial data")
    return (root(3)*low/(2*PI_HI),
            root(3, True)*(low+term(104)+tail)/(2*PI))


def basis(j, z, derivative):
    # The terms alternate and decrease past the initial terms for 3/4 <= z <= 3.
    a = Q(1)
    total = Q(0)
    for k in range(26):
        n = j + 3*k
        total += a * (n if derivative else 1) * Q(z)**(n-derivative)
        if k == 24:
            upper = total
        a /= -(n+2)*(n+3)
    return total, upper


def airy():
    data = [initial(j) for j in (0, 1)]
    for z, bound in enumerate((955, 879, 749), 1):
        energy = Q(0)
        for derivative in (0, 1):
            lo = hi = Q(0)
            for j, pair in enumerate(data):
                products = [a*b for a in pair for b in basis(j, z, derivative)]
                lo += min(products)
                hi += max(products)
            if z == 1:
                require(lo > 0, "first lobe")
            energy += max(lo*lo, hi*hi)/z**derivative
        require(32*energy**3 < Q(bound, 1000)**6, f"Airy energy at {z}")


def bulk():
    require(1+2*root(2, True)*(8+Q(5, 2)*root(2, True))/256 < Q("1.064")**2,
            "local weight")
    require(root(2, True)*Q(5, 2) < Q("3.536"), "global weight")
    for left, saving, width, goal in (
            (Q(7, 2), 4, "2.66", ".992"), (4, 8, "2.66", ".990"),
            (8, 0, "3.536", ".989"), (Q(7, 2), Q("3.8"), "2.5", ".951"),
            (Q("3.8"), Q("5.5"), "2.5", ".953"), (Q("5.5"), 8, "2.5", ".879"), (8, 0, "2.5", ".846")):
        q = Q(width)
        b = left/q
        require(b > 1 and left+q < 256/root(2, True), "tent support")
        tent = Q(4, 3)*((b+1)*root(b+1, True) - 2*b*root(b) + (b-1)*root(b-1, True))
        cost = Q(8, 5) - (Q(1, saving) if saving else 0)
        require(cost+root(root(2, True)*q, True)*tent < Q(goal)*PI, "bulk")


def airy_lobe():
    """Locate the peak by sign, bound both flanks, and bound the quintic term."""
    data = [initial(j) for j in (0, 1)]

    def interval(x, derivative):
        lo = hi = Q(0)
        for j, pair in enumerate(data):
            products = [a*b for a in pair for b in basis(j, x, derivative)]
            lo += min(products)
            hi += max(products)
        return lo, hi

    # Concave lower polynomial Y(0)(1-s^3/6)+Y'(0)s(1-s^3/12).
    require(2*data[1][0] > data[0][1], "positivity at two")
    require(interval(1, 1)[0] > 0, "positive derivative")
    left, right = Q("1.01879"), Q("1.01880")
    lower, slope = interval(left, 1)
    require(lower > 0 and interval(right, 1)[1] < 0, "peak bracket")
    ylo, yhi = interval(left, 0)
    yhi += (right-left)*slope
    require(32*((1+1/root(2, True))*ylo)**6 > Q("1.6293167")**6, "entry lower")
    require(32*((1+1/root(2))*yhi)**6 < Q("1.6293168")**6, "entry upper")
    require(32*interval(1, 0)[0]**6 > Q(".954")**6, "lower threshold")
    for x in (Q(3, 4), Q(5, 4)):
        lo, hi = interval(x, 0)
        require(lo > Q(".5") and 32*hi**6 < Q(".927")**6, "flanks")
    lo, hi = interval(Q(5, 4), 1)
    require(lo > -Q(".14") and hi < 0, "negative derivative")
    require(Q(".01") < 7/(480*root(2, True)) and 7/(480*root(2)) < Q(".011"),
            "quintic coefficient")
    require(Q(".01")*32*(4*Q(".75")/2-Q("1.25")**2*Q(".14")) > Q(".4"),
            "signed correction")
    require((1+1/root(2, True))*Q(".954") > Q("1.623"), "finite threshold")


def sharp_entry():
    # Bound the remainder after subtracting the quintic term.
    require(Q(7, 192)+Q(49, 9216)/4 < Q(".038"), "squared polynomial")
    require(1+Q(1, 8)+Q(1, 192)+Q(".038")/64 < Q("1.14"), "factor")
    require(Q(1, 12)+Q(".076")+Q(1, 144)+Q(".038")*(Q(1, 4)+Q(1, 48))
            + Q(".047")*Q("1.14") < Q(".233"), "series numerator")
    require(root(Q(".85"))+1-Q(1, 16)-Q(7, 1536) > Q("1.77"), "radial branch")
    require(Q(".233")/(Q("1.74")*Q("1.77")*7*root(2)) < Q(".008"), "seventh")
    c = Q(5, 4)
    d = c/6
    b = Q("7.84")
    amp = exp_hi(Q(".75")*c+Q(".06")*c**3)
    even = [Q(1)]
    for j in range(1, 6):
        even.append(even[-1]*(2*j-1)/(2*d))

    def moment(n):
        return sum(Q(factorial(n), factorial(j)*factorial(n-j))*c**(2*(n-j))*even[j]
                   for j in range(n+1))

    central = amp/(2*root(PI*d))*(Q(".008")*root(moment(3)*moment(4), True)
                                 + Q(".017")**2*moment(5)/2)
    require(central < 46, "second-order error")
    require(1+(c/b)**2 < Q("1.02")**2 and d*b*b > 3, "shifted tails")
    correction = Q(".011")*Q("1.02")**5*(b**5+2*b**3/d+2*b/d**2)/256
    tail = 256**2 * (amp*(2+correction)/(2*PI*d*b*exp_sum(d*b*b, 50)) + Q("1e-10"))
    require(tail < 1 and Q(47, 256) < Q(".4"), "tail with quintic term")


def contour():
    # Bound both tails. exp(-x) <= 1 / sum_{j=0}^n x^j / j! for x >= 0.
    require(16*Q("1.43")/2/exp_sum(132, 16) < Q("1e-10"), "far half")
    for h, c, peak, scalar, plain in (
            ("1.25", "1.25", ".955", ".990", ".975"),
            ("2.5", ".75", ".879", ".987", ".961"),
            ("2.5", ".9", ".879", "1.01", ".953"),
            ("3.5", ".75", ".749", ".976", ".920")):
        h, c = Q(h), Q(c)
        d = c/6
        b = Q("7.84")
        amp = exp_hi(h*c+Q(".06")*c**3)
        tail = Q("1e-10") + amp*Q("2.43")/(2*PI*d*b*exp_sum(d*b*b, 50))
        fifth = (2/d**2 + Q(5, 2)*c*c/d + Q(15, 8)*c**4)/root(PI*d) + c**5
        factor = amp/(512*root(PI*d))
        common = Q(peak)+tail+factor*Q(".017")*fifth
        require(common < Q(plain), f"plain at h={h}")
        require(common+factor*Q(".28")*(1/(2*d)+c*c) < Q(scalar), f"scalar at h={h}")
    outside = exp_hi(Q(".06")*Q(5, 4)**3)/(2*root(PI*Q(5, 24)))
    require(Q("1.43")*outside+Q("1e-10") < Q(".994"), "exterior")
    require(2*(outside+Q("1e-10")) < Q("1.4"), "exterior diagonal")
    require((1+1/root(2))*Q(".975") < Q(5, 3), "interior diagonal")


if __name__ == "__main__":
    for check in (small_angles, airy, bulk, contour, airy_lobe, sharp_entry):
        check()
        print(check.__name__, "passed")
