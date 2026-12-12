# SPDX-License-Identifier: Apache-2.0
"""Finite-frequency lattice integral, normalized by 2*pi. Integer arithmetic only."""

from fractions import Fraction as Q
from functools import lru_cache
from math import factorial

S = 10**80
N = 96          # Keep Fourier modes |n| < N.
K = 80          # Keep terms 0,...,K-1 in each Bessel and trig series.
ERR = Q(1, 10**50)  # Per real/imag component, including local derivatives.


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


def atan_bounds(d):
    # Alternating series, even number of terms.
    a = sum(Q((-1)**j, (2*j+1) * d**(2*j+1)) for j in range(80))
    return a, a + Q(1, 161*d**161)


a0, a1 = atan_bounds(5)
b0, b1 = atan_bounds(239)
P = (S*(16*a0 - 4*b1)) // 1
require(S*(16*a1 - 4*b0) < P+1, "Machin interval")
PI_LO, PI_HI = Q(P, S), Q(P+1, S)


def budgets():
    """Majorants proved in PROOF.md, including the order and inner truncations."""
    require(3 < PI_LO < PI_HI < Q(22, 7), "pi bounds")
    require((N, K, S) == (96, 80, 10**80), "rederive budgets for other parameters")
    require(PI_HI**2 < 10, "pi squared")
    outer = 2*9*Q(10**N, factorial(N)) / (1-Q(10, N+1))
    inner = 2*3**10 * Q(10**K, factorial(K))**2 / (1-Q(100, (K+1)**2))
    rounding = Q(2*N*K*(N+K)*3**30, S)
    trig = Q(2**(2*K), factorial(2*K)) + Q(K**2*3**4 + 8, S)
    require(trig < Q(1, 10**73), "reduced trig")
    require(outer + inner + rounding < Q(3, 10**53), "Fourier tail")
    require(10*(outer+inner+rounding) + 2*N*2*Q(10**12, S) < ERR,
            "derivative budget")


@lru_cache(maxsize=1024)
def bessel(t):
    """Fixed point J_n(t), with sign of i**n folded into alternating pairs."""
    require(0 <= t <= 20, "time outside [0,20]")
    a, b = t.numerator, 2*t.denominator
    aa, bb = a*a, b*b
    lead = S
    row = []
    for n in range(N):
        if n:
            lead = (lead*a) // (b*n)
        term = value = lead
        for j in range(1, K):
            term = (term*aa) // (bb*j*(j+n))
            if term == 0:
                break  # The remaining rounded terms are exactly zero.
            value += -term if j % 2 else term
        row.append(-value if n % 4 >= 2 else value)
    return tuple(row)


@lru_cache(maxsize=1024)
def reduced(r):
    """S times sinc(pi*r) and cos(pi*r), |r| <= 1/2."""
    require(abs(r) <= Q(1, 2), "range reduction")
    a, b = P*r.numerator, S*r.denominator
    aa, bb = a*a, b*b
    u = v = sinc = cosine = S
    for j in range(1, K):
        u = (u*aa) // (bb*(2*j)*(2*j+1))
        v = (v*aa) // (bb*(2*j)*(2*j-1))
        if not (u or v):
            break
        sinc += -u if j % 2 else u
        cosine += -v if j % 2 else v
    return sinc, cosine


@lru_cache(maxsize=2048)
def cardinal(x, order=0):
    """S times the paired sinc weights and optionally their local derivatives."""
    m = round(x)
    r = x-m
    require(order in (0, 1, 2) and (not order or abs(r) >= Q(1, 3)),
            "derivatives require distance >= 1/3 from integers")
    z, c = reduced(r)
    a, b = r.numerator, r.denominator

    def term(n):
        d = a + b*(m-n)
        if not d:
            return z
        sign = (-1 if (m-n) % 2 else 1)
        w = (sign*z*a) // d
        if not order:
            return w
        first = ((sign*c-w)*b) // d
        if order == 1:
            return first
        return (-P*P*w) // (S*S) - (2*first*b) // d

    return (term(0),) + tuple(term(n)+term(-n) for n in range(1, N))


def sample(t, x, order=0):
    """Real and imaginary parts in units 1/S², normalized by 2π."""
    require(isinstance(t, (int, Q)) and isinstance(x, (int, Q)), "exact inputs required")
    f = bessel(t)
    h = cardinal(x, order)
    return (sum(f[k]*h[k] for k in range(0, N, 2)),
            sum(f[k]*h[k] for k in range(1, N, 2)))


def interval(v, places=45):
    """Outward decimal enclosure of a component returned by sample()."""
    def fmt(n):
        sign = "-" if n < 0 else ""
        w = str(abs(n)).zfill(places+1)
        return sign + w[:-places] + "." + w[-places:]
    center = Q(v, S*S)
    return [fmt(((center-ERR)*10**places)//1), fmt(-(((-center-ERR)*10**places)//1))]


if __name__ == "__main__":
    import argparse
    import csv
    import sys

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("time", type=Q)
    parser.add_argument("frequency", nargs="+", type=Q)
    args = parser.parse_args()
    budgets()
    if not 0 <= args.time <= 20:
        parser.error("time must lie in [0,20]")
    writer = csv.writer(sys.stdout, lineterminator="\n")
    writer.writerow(["t", "xi", "real_lo", "real_hi", "imag_lo", "imag_hi"])
    for freq in args.frequency:
        real, imag = sample(args.time, freq)
        writer.writerow([args.time, freq, *interval(real), *interval(imag)])
