# SPDX-License-Identifier: Apache-2.0
"""Independent finite reconfirmation of the classical integer-site maximum."""

from fractions import Fraction as Q

from certify import Box, WIDTH, G, R, power, tail
from spectrum import PI_LO, PI_HI, S, ERR, sample, require, budgets

T0 = Q("0.78366281850347015136028458931813615971105980454994")
A0 = Q("0.785746870498512861445954273540640779592261484")
C0 = Q("4.936993191878597288615644135269595012624627845")
CUTOFF = Q(".7857467")


def check_center():
    def at(k, coord):
        return Q(sample(T0, k)[coord], S*S)

    def enclose(x, radius):
        return Box(x-radius-ERR, x+radius+ERR)

    require(4*R < T0 and Q(1, 4) < T0-R < T0+R < 20, "interior")
    f = at(0, 0)
    fp = -at(1, 1)
    fpp = -(at(2, 0)+f)/2
    a = enclose(f, 0)
    grad = enclose(fp, 0)/a + Box(1/(3*T0))
    require(grad.norm() < G, "gradient")
    t, b = Box(T0-R, T0+R), enclose(f, R)
    ratio = enclose(fp, R)/b
    h = enclose(fpp, R)/b - ratio*ratio - Box(1)/(Box(3)*t*t)
    require(h.hi < -1 and G < R, "curvature")
    require(Q("4.93") < 2*PI_LO*CUTOFF and CUTOFF < A0, "barrier")
    for low, scale in [(A0, Box(1)), (C0, Box(2*PI_LO, 2*PI_HI))]:
        require(low > 0 and low**3 < T0*(a.lo*scale.lo)**3, "lower")
        require(T0*(a.hi*scale.hi)**3 < ((low+WIDTH)*(1-G**2/2))**3, "upper")


def cover_sites():
    d = 4
    active = [(i, n) for i in range(1, 20*d) for n in range(25)]
    area = Q(0)
    inner = 0
    print("denominator, tested, excluded, inner, split")
    while active:
        require(d <= 65536, "remaining site intervals")
        limit = CUTOFF-Q(3, d*d)-6*ERR
        require(limit > 0, "too coarse")
        bound = (limit.numerator*S*S)**6
        factor = limit.denominator**6

        def below(j, n):
            num, den = power(Q(j, d), n)
            return num*factor < den*bound

        new = []
        removed = kept = 0
        for i, n in active:
            if below(i, n) and below(i+1, n):
                removed += 1
            elif n == 0 and T0-R <= Q(i, d) and Q(i+1, d) <= T0+R:
                kept += 1
            else:
                new.extend([(2*i, n), (2*i+1, n)])
        print(d, len(active), removed, kept, len(new)//2)
        area += Q(removed+kept, d)
        inner += kept
        d *= 2
        active = new
    require(inner > 0 and area == 25*Q(79, 4), "site intervals")


if __name__ == "__main__":
    budgets()
    tail()
    check_center()
    cover_sites()
    print("Integer target passed. See INTEGER.md.")
