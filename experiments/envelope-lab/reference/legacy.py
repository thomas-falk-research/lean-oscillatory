# SPDX-License-Identifier: Apache-2.0
"""Fractional-order turning region of the normalized 1D lattice kernel."""

from fractions import Fraction as Q
from functools import lru_cache
from math import factorial

from flint import acb, arb, ctx

BITS = 192
DEGREE = 96
I = acb(0, 1)


def real(x):
    return arb(x.numerator)/x.denominator


def ensure(ok, why):
    if not ok:
        raise ArithmeticError(why)


def proof_constants():
    # Bound the exponent on the Bernstein ellipse and the real tail.
    a = arb(1)/arb(3).sqrt()
    w = 9*(1+a*a).sqrt()
    rem = w**5/(120*64)/(1-w**2/(42*64))
    ensure(4*a/9*54 + 2*w + rem < 52, "analytic majorant")
    ensure((arb(11)/24-arb(1)/16)*a > arb(".22"), "real axis decay")
    ensure(16*a-arb(".22")*512 < -100 and (64-2)*8*a > 100, "tail")
    ensure(8*(1+a*a).sqrt() < 10, "Jacobian")
    ensure(DEGREE == 96 and 10*8*arb(52).exp()/2**(2*DEGREE) < arb("1e-32"),
           "quadrature")


@lru_cache(maxsize=2)
def nodes(bits):
    # Return w=(1+i/sqrt(3))*s and transformed Gauss weights for s in [0,8].
    ensure(ctx.prec == bits, "precision changed")
    proof_constants()
    lam = 1+I/arb(3).sqrt()
    def node(k):
        x, weight = arb.legendre_p_root(DEGREE, k, weight=True)
        return 4*lam*(1+x), 4*lam*weight
    return tuple(node(k) for k in range(DEGREE))


def endpoint(t, nu):
    # Integral of exp(-nu*s-it*cosh(s)), before the sin(pi*nu)/pi factor.
    term = total = acb(1)/nu
    for j in range(1, 41):
        ensure(nu > j, "endpoint moment does not exist")
        term = term*(-I*t)*(2*j-1)/(nu*nu-j*j)
        if abs(term) < arb("1e-36"):
            e = arb(0, abs(term))
            return (-I*t).exp()*total + acb(e, e), j
        total += term
    raise ArithmeticError("endpoint truncation inconclusive")


@lru_cache(maxsize=256)
def coefficient(n, ell):
    """Coefficient of y^(2n+3*ell) at order n in the phase exponential."""
    if n == 0:
        return Q(int(ell == 0))
    if ell < 1 or ell > n:
        return Q(0)
    return -sum(Q(k, n*factorial(2*k+3))*coefficient(n-k, ell-1)
                for k in range(1, n+1))


def airy_order(r):
    q = 32/(r*r)
    for count in range(1, 13):
        if 50*q**count < arb("1e-33")*r:
            return count
    return 0


def airy_bessel(r, delta, count):
    """Cauchy-bounded Airy derivative expansion of J_(t+delta*r)(t)."""
    check_airy(ctx.prec)
    ensure(1 <= count <= 12, "invalid expansion length")
    k = arb(2).root(3)
    y = k*delta
    deriv = [k*y.airy_ai(), k*k*y.airy_ai(1)]
    for m in range(5*(count-1)-1):
        deriv.append(2*delta*deriv[m]+2*m*deriv[max(0, m-1)])
    total = deriv[0]
    h = 1/(r*r)
    for n in range(1, count):
        total += h**n*sum(real(coefficient(n, j))*deriv[2*n+3*j] for j in range(1, n+1))
    q = 32*h
    return total/r + arb(0, 50*q**count/r + 3*arb(-100).exp())


@lru_cache(maxsize=2)
def check_airy(bits):
    proof_constants()
    a = 1/arb(3).sqrt()
    u = arb(8)/3
    b = arb(".215")
    ensure(4*a/9*(1-u/(20*(1-u/42))) > b, "Cauchy majorant")
    s = (2*a/(3*b)).sqrt()
    ensure(2*a*s-b*s**3 < 2 and 8*2*arb(2).exp()*2*a/arb.pi() < 50, "core")
    ensure(16*a-512*b < -100 and 2*a-192*b < -40, "cut tail")


def contour(t, nu, r):
    total = arb(0)
    for w, weight in nodes(BITS):
        z = w/r
        total += (weight*(I*(nu*z-t*z.sin())).exp()).real
    quad = 8*arb(52).exp()/2**(2*DEGREE)
    err = 10*quad/(arb.pi()*r) + 2*arb(-100).exp()
    return total/(arb.pi()*r) + arb(0, err)


def turning(time, frequency, route="auto"):
    """Return a complex ball for I/(2*pi) plus endpoint count and Airy count (-1 for raised J)."""
    if not all(isinstance(z, (int, Q)) for z in (time, frequency)):
        raise ValueError("use exact rational inputs")
    frequency = abs(frequency)
    if not (512 <= time <= 10**18 and abs(frequency-time)**3 <= 8*time):
        raise ValueError("require 512 <= t <= 10^18 and |xi|-t within ±2*cbrt(t)")
    with ctx.workprec(BITS):
        t, nu = real(time), real(frequency)
        r = t.root(3)
        if route not in ("auto", "contour", "airy", "raised"):
            raise ValueError("unknown route")
        if route == "raised" and time > 8192:
            raise ValueError("raised route is limited to t <= 8192")
        count = airy_order(r) if route in ("auto", "airy") else 0
        if not count and route == "airy":
            raise ValueError("Airy truncation too wide, use auto")
        if route == "raised" or (route == "auto" and time <= 1024):
            with ctx.workprec(176 + (5*time)//6):
                value = real(time).bessel_j(real(frequency))
            if value.is_finite() and value.rad() < arb("1e-34"):
                j, count = value, -1
            elif route == "raised":
                raise ArithmeticError("raised J inconclusive")
            else:
                j = contour(t, nu, r)
        elif count:
            j = airy_bessel(r, (nu-t)/r, count)
        else:
            j = contour(t, nu, r)
        out = acb(nu/2).exp_pi_i()*j
        steps = 0
        if frequency.denominator != 1:
            h, steps = endpoint(t, nu)
            out += nu.sin_pi()/arb.pi()*h
        ensure(out.is_finite() and out.rad() < arb("1e-30"), "accuracy check failed")
        return out, steps, count


def windowed(time, frequency, route="auto"):
    """Fourier window 1-cos(k)^4. All five displaced queries must be in range."""
    with ctx.workprec(BITS):
        offsets = ((0, 10), (-2, -4), (2, -4), (-4, -1), (4, -1))
        z = sum(w*turning(time, frequency+k, route)[0] for k, w in offsets)/16
        ensure(z.is_finite() and z.rad() < arb("1e-30"), "window error")
        return z


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("time", type=Q)
    parser.add_argument("frequency", nargs="+", type=Q)
    parser.add_argument("--route", choices=("auto", "contour", "airy", "raised"), default="auto")
    parser.add_argument("--window", action="store_true", help="apply the 1-cos^4 taper")
    args = parser.parse_args()
    with ctx.workprec(BITS):
        try:
            for x in args.frequency:
                if args.window:
                    z = windowed(args.time, x, args.route)
                    print(f"xi={x}  windowed F={z.str(34)}  |F|²={(abs(z)**2).str(34)}")
                    continue
                z, j, count = turning(args.time, x, args.route)
                method = "raised J" if count < 0 else (f"Airy {count}" if count else f"Gauss {DEGREE}")
                print(f"xi={x}  F={z.str(34)}  |F|²={(abs(z)**2).str(34)}  endpoint={j}  {method}")
        except (ValueError, ArithmeticError) as exc:
            parser.error(str(exc))
