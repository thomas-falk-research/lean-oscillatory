# SPDX-License-Identifier: Apache-2.0
"""Check the envelope inequalities and construct high-time near-extremizers."""
from fractions import Fraction as Q

from flint import arb, ctx

from envelope import thresholds
from front import ensure, real, turning

LEFT = Q("-0.808616517465501814114013381116139305690865659030964")
RIGHT = LEFT + Q(1, 10**51)


def constants():
    pi = arb.pi()
    k = arb(2).root(3)
    ensure((k*real(LEFT)).airy_ai(1) > 0 and (k*real(RIGHT)).airy_ai(1) < 0,
           "Airy root signs")
    d = arb(real((LEFT+RIGHT)/2), real(RIGHT-LEFT)/2)
    b = k*(k*d).airy_ai()
    c = -2*d*b/15
    ensure(arb(".6748") < b < arb(".675"), "Airy maximum")
    print("detuning", d.str(42))
    print("leading constant", b.str(42))
    print("real limsup", (c+1/pi).str(42))
    print("integer limsup", c.str(42))
    print("integer liminf", (c+d*b/4).str(42))
    # Three regions for t >= 64. Substitute q=t^(-2/3) <= 1/16.
    a = arb(2)/pi
    ensure((2*(arb(9)/5).root(4)+1)/(2*(2*pi).sqrt()) < b, "low orders")
    ensure(a.sqrt()/arb(2).root(4) < b, "middle intercept")
    ensure(a.sqrt()/(4*(arb(31)/16)*(arb(31)/16).root(4)) + 3/(2*pi)
           < arb(".59"), "middle slope")
    ensure(b/3*(arb(16)/15)*(arb(16)/15).root(3)+16/(15*pi) < arb(".59"),
           "high slope")
    return d, b, c


def cases():
    d, b, c = constants()
    center = (LEFT+RIGHT)/2
    # Choose the time so that the predicted front is at v. Times are exact
    # rationals after rounding. No root solve is trusted for the observed scores.
    def time_at(v):
        t = real(v)
        for _ in range(5):
            t = real(v)-real(center)*t.root(3)
        return Q(int((t*10**25).floor().unique_fmpz()), 10**25)

    def residual(t, x):
        amp = abs(turning(t, x)[0])
        return real(t)*amp-b*real(t).root(3)**2

    for offset in (Q(0), Q(1, 2)):
        n = 10**15
        t = time_at(n+offset)
        prediction = c+d*b*real(offset)**2
        v = residual(t, n)
        ensure(abs(v-prediction) < arb(".0001"), "integer prediction")
        print("integer witness", "t =", t, "x =", n, "residual", v.str(12))

    # Look for a near-saturating phase among a fixed set of 4096 half orders.
    best = arb(-2)
    for j in range(4096):
        x = Q(10**15+2*j)+Q(1, 2)
        t = time_at(x)
        proj = (real(t)+arb.pi()*real(x)/2).cos()
        if proj > best:
            best, t0, x0 = proj, t, x
    v = residual(t0, x0)
    print("fractional witness", "t =", t0, "x =", x0, "residual", v.str(12))
    ensure(abs(v-c-1/arb.pi()) < arb(".00001"), "limsup witness")
    for n in (10**12, 10**15):
        v0 = n+Q(1, 3)
        t = time_at(v0)
        for j in range(-8, 9):
            x = v0+Q(j, 8)
            phase = (real(t)+arb.pi()*real(x)/2).cos()*real(x).sin_pi()/arb.pi()
            predicted = c+d*b*real(x-v0)**2+phase
            ensure(abs(residual(t, x)-predicted) < arb(".001"), "phase penalty")
    print("34 bounded-shift checks")
    for e in [Q("0.5"), Q("0.1"), Q("0.05"), Q("0.01")]:
        old, peak, late = thresholds(e)
        ensure(peak < old and late >= 64, "threshold ordering")
        for t in (late-1, late):
            value = arb(".675")/arb(t).root(3)+arb(".59")/t
            ensure((value < real(e)) if t == late else (t < 64 or value > real(e)),
                   "threshold crossing")
        print("thresholds", e, old, peak, late, min(peak, late))


if __name__ == "__main__":
    with ctx.workprec(256):
        cases()
    print("PASS")
