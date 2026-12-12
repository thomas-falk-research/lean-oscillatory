# SPDX-License-Identifier: Apache-2.0
"""Numerical falsification tests using direct integration and a second contour."""

from fractions import Fraction as Q
from math import factorial
from random import Random
from unittest.mock import patch

from flint import acb, arb, ctx

import certify
import integer_peak
from crosscheck import check, direct, gauss
from front import real, turning, windowed
from spectrum import S, ERR, sample, budgets

I = acb(0, 1)


def must_reject(action):
    try:
        action()
    except (ValueError, ArithmeticError):
        return
    raise AssertionError("incorrect data accepted")


def tamper():
    for key, bad in [("X", certify.X+Q(1, 10**31)), ("C", certify.C+certify.WIDTH),
                     ("A", certify.A-certify.WIDTH), ("MU", Q(1)), ("R", Q(1, 10))]:
        with patch.object(certify, key, bad):
            must_reject(certify.local)
    with patch.object(integer_peak, "T0", integer_peak.T0 + Q(1, 10**32)):
        must_reject(integer_peak.check_center)
    with patch("spectrum.N", 60):
        must_reject(budgets)
    for t, x in [(511, 511), (512, 495), (512, 529), (10**18+1, 10**18),
                 (512.0, 512), (512, 512.0)]:
        must_reject(lambda: turning(t, x))
    must_reject(lambda: turning(512, 512, "airy"))
    must_reject(lambda: windowed(512, 496))
    must_reject(lambda: sample(21, 0))
    must_reject(lambda: sample(3, Q(99999, 100000), 1))
    print("Mutations, precision guard and invalid requests rejected")


def compact():
    rng = Random(971603)
    ts = [0, Q(1, 10**50), Q(1, 2), 20, certify.T]
    xs = [0, -1, 24, -24, certify.X, Q(1, 2), 3+Q(1, 10**100), 8-Q(1, 10**110)]
    ts.extend(Q(rng.randrange(20000), 1000) for _ in range(12))
    xs.extend(Q(rng.randrange(-24000, 24000), 1000) for _ in range(16))
    vals = gauss(list(map(real, ts)), list(map(real, xs)), 84)
    err = real(ERR)
    for t, row in zip(ts, vals):
        for x, z in zip(xs, row):
            u, v = sample(t, x)
            check(abs(acb(arb(u), arb(v))/(S*S)-z) < err, ("finite", t, x))
    for j in (1, 2):
        for x in [certify.X, Q(1, 3), -Q(1, 2), Q(-71, 3)]:
            for t in (certify.T, 20):
                u, v = sample(t, x, j)
                check(abs(acb(arb(u), arb(v))/(S*S)-direct(real(t), real(x), 0, j)) < err,
                      ("derivative", j, x))
    print("Compact:", len(ts)*len(xs), "Gauss checks and 16 derivative checks")
    hist = certify.cover(6)
    print("Alternate integer mesh passed in", len(hist), "levels")


def site_control():
    t = real(integer_peak.T0)
    z = direct(t, arb(0))
    j = t.bessel_j(0)
    check(j.overlaps(z.real) and abs(z-j) < arb("1e-60"), "site integral")
    check(abs(1/(3*t)-t.bessel_j(1)/j) < arb("1e-47"), "site derivative")
    check(real(integer_peak.A0) < t.root(3)*j < real(integer_peak.A0+certify.WIDTH),
          "site score")
    x = real(certify.X)
    v = real(certify.T)
    f = direct(v, x)
    omitted = (acb(x/2).exp_pi_i()*v.bessel_j(x))
    check(abs(f-omitted) > arb(".01"), "omitted endpoint undetected")
    check(abs(f)*v.root(3) > real(integer_peak.A0+certify.WIDTH),
          "counterexample to off-bin integer bound")
    print("Integer witness verified, missing endpoint and off-bin integer bound rejected")


def alternate(time, frequency):
    """Slope 1/2, adaptive integration, polynomial sine and a real Laplace tail."""
    t, x = real(time), real(abs(frequency))
    r = t.root(3)
    c = 1+I/2
    coef = [arb((-1)**(j+1))/factorial(2*j+1) for j in range(1, 26)]

    def ray(u, _):
        z = c*u/r
        b = acb(0)
        for a in reversed(coef):
            b = b*z*z+a
        return (I*((x-t)*z + t*z**3*b)).exp()*c

    raw = acb.integral(ray, 0, 8).real/(arb.pi()*r)
    j = raw + arb(0, "1e-39")
    phase = (I*arb.pi()*x/2).exp()
    h = acb.integral(lambda y, _: (-y-I*t*(y/x).cosh()).exp(), 0, 106)/x
    e = arb(0, arb(-106).exp()/x)
    return phase*j+(arb.pi()*x).sin()*(h+acb(e, e))/arb.pi()


def fronts():
    rng = Random(572814)
    count = 0
    for a in [8, 11, 50, 140, 200, 300, 1000, 10000, 1000000]:
        t = a**3
        offsets = [-2*a, 2*a, Q(1, 2), -a+Q(1, 10**40), Q(-1, 10**50)]
        offsets.extend(Q(rng.randint(-2000*a, 2000*a), 1000) for _ in range(8))
        for d in offsets:
            x = t+d
            z, _, _ = turning(t, -x)
            other = turning(t, x, "contour")[0]
            check(z.overlaps(other) and abs(z-other) < arb("1e-30"), ("paths", t, d))
            if a == 8 or (a == 11 and d in offsets[:4]):
                w = direct(real(t), real(x))
                check(w.overlaps(z) and abs(w-z) < arb("1e-30"), ("original", t, d))
            count += 1
        for d in [-2*a, Q(1, 2), Q(4*a-1, 2)]:
            u = alternate(t, t+d)
            v = turning(t, t+d)[0]
            check(u.overlaps(v) and abs(u-v) < arb("1e-30"), ("alternate", t, d))
    print("Front:", count, "reflection/path checks, 17 original integrals, 27 alternate paths")


def taper():
    pi = arb.pi()
    time, x = 512, Q(1025, 2)
    raw = acb.integral(lambda k, _: (1-k.cos()**4)*(I*(time*k.cos()+real(x)*k)).exp(),
                       -pi, pi)/(2*pi)
    w = windowed(time, x)
    check(w.overlaps(raw) and abs(w-raw) < arb("1e-30"), "direct window")
    print("t, absolute scaled residual before and after the taper at half order")
    for a in (8, 20, 100, 1000, 10000, 1000000):
        t = a**3
        for d in [Q(1, 2), -a+Q(1, 4), a, Q(0), Q(1, 10**12)]:
            x = t+d
            delta = real(d)/a
            k = arb(2).root(3)
            A = k*(k*delta).airy_ai()
            Ap = k*k*(k*delta).airy_ai(1)
            B = -(4*delta*A+delta*delta*Ap)/30
            phase = acb(-real(x)/2).exp_pi_i()
            z = turning(t, x)[0]
            v = windowed(t, x)
            before = t*phase*z - a*a*A - B
            after = t*phase*v - a*a*A - B
            endpoint = phase*(-I*t).exp()*real(x).sin_pi()/pi
            check(abs(before-endpoint)*a*a < 5, "two-term formula")
            if d == Q(1, 2):
                check(abs(before) > arb(".3") and abs(after) < 10/arb(a)**2, "taper")
                print(t, abs(before).str(9), abs(after).str(9))
                check(not z.overlaps(v), "window changes target")


if __name__ == "__main__":
    with ctx.workprec(240):
        tamper()
        compact()
        site_control()
        fronts()
        taper()
    print("PASS")
