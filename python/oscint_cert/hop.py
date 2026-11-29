# SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>
#
# SPDX-License-Identifier: Apache-2.0
"""The arithmetic of the certificate kind `hop-entry` (contract 0.2, section 8; statement HOP-E, frozen and proved in
Lean; the kind stays gated): exact Gaussian-integer recurrence and rational enclosures. No floating point.

Written from the Lean definitions of `OscInt/Statements/FiniteRangePropagation.lean`:
  gaussWalk:       W_0 = delta_y,  W_{k+1}(x) = sum_{z in S} c(z) * W_k(x - z)
  gaussTaylorNum:  A_0 = delta_y,  A_{k+1}(x) = (b*D*(k+1)) * A_k(x) + (i*a)^(k+1) * W_{k+1}(x)
  P = A_N(x) / ((b*D)^N * N!),  M' = sum_{z in S} (|Re c(z)| + |Im c(z)|) / D,  r = (|a/b| * M')^(N+1) / (N+1)!
The recurrence for A is pointwise in x, so only A_N at the target is formed; W_k is formed on its whole support.
A Gaussian integer is a pair (re, im) of Python ints.
"""
from fractions import Fraction as F
from math import factorial, isqrt, lcm

from . import rational as R

GATE = "hop-entry is gated: statement HOP-E has not passed the acceptance protocol"

MAX_D = 4
MAX_HOPS = 64
MAX_OFFSET = 1000
MAX_DEGREE = 256
MAX_SITE = 10**6
MAX_DIGITS = 100
RECOMPUTE_CAP = 210

# The conformance envelope (contract 0.2, section 8, revision 2, item 4'): at most 16 entries, N <= 32, at most 2000
# sites in R_N(y), and D (the least common multiple of the reduced coefficient denominators), the reduced time's
# numerator and denominator, and every reduced coefficient numerator at most 10^6 in modulus. Every input in it is
# decided by exact arithmetic: no work limit applies while the input is in the envelope and every support of W_k has
# at most 2000 sites (supp W_k is inside R_k(y), inside R_N(y)). Outside the envelope, work is counted in site-hop
# products, each weighted by the size of its two factors in units of 2048 bits, and a step that would take the
# weighted work above OUTSIDE_WORK, or numbers holding more than OUTSIDE_BITS bits, is UNRESOLVED (the budget).
# There is no approximate evaluation path (revision 2, item 4').
ENVELOPE_ENTRIES = 16
ENVELOPE_DEGREE = 32
ENVELOPE_SITES = 2000
ENVELOPE_MAGNITUDE = 10**6
WEIGHT_UNIT = 2048
OUTSIDE_WORK = 4 * 10**6
OUTSIDE_BITS = 4 * 10**8


def in_envelope(v):
    """The conformance envelope of item 4', apart from the sites of R_N(y) (counted during the recurrence), for
    validated values `v` (hops as (z, re, im) with Fraction coefficients, t, degree)."""
    hops, t = v["hops"], v["t"]
    m = ENVELOPE_MAGNITUDE
    return (len(hops) <= ENVELOPE_ENTRIES and v["degree"] <= ENVELOPE_DEGREE and common_denominator(hops) <= m and
            abs(t.numerator) <= m and t.denominator <= m and
            all(abs(re.numerator) <= m and abs(im.numerator) <= m for _, re, im in hops))


def _over_budget(what):
    return R.Unresolved(f"hop-entry: the recurrence exceeds the checker's budget ({what}), outside the conformance "
                        "envelope of 16 entries, N <= 32, 2000 sites in R_N(y) and D, the time's numerator and "
                        "denominator and every coefficient numerator at most 10^6")


def _weight(bits):
    return max(1, -(-bits // WEIGHT_UNIT))


def _bits(g):
    return max(abs(g[0]).bit_length(), abs(g[1]).bit_length())


def gmul(p, q):
    return (p[0] * q[0] - p[1] * q[1], p[0] * q[1] + p[1] * q[0])


def gpow(p, k):
    r = (1, 0)
    for _ in range(k):
        r = gmul(r, p)
    return r


def common_denominator(hops):
    """D: the least common multiple of the (reduced) denominators of every re and im; 1 for no hops."""
    D = 1
    for _, re, im in hops:
        D = lcm(D, re.denominator, im.denominator)
    return D


def numerators(hops, D):
    """c(z) = D * h(z) as Gaussian integers, as a list of (z, (re, im))."""
    out = []
    for z, re, im in hops:
        cr, ci = re * D, im * D
        if cr.denominator != 1 or ci.denominator != 1:  # cannot happen for D a common multiple
            raise ArithmeticError("hop-entry: D is not a common denominator")
        out.append((z, (cr.numerator, ci.numerator)))
    return out


def _shift(x, z):
    return tuple(a + b for a, b in zip(x, z))


def taylor_numerator(c, D, a, b, y, x, N, envelope=True):
    """A_N(x) of gaussTaylorNum, by the recurrence, with W_k of gaussWalk formed on its support. With `envelope`
    true (the input is in the envelope of item 4') no limit applies while every support has at most 2000 sites;
    otherwise the budget does (R.Unresolved beyond it)."""
    W = {tuple(y): (1, 0)}                        # W_0 = delta_y
    x = tuple(x)
    A = (1, 0) if x == tuple(y) else (0, 0)       # A_0(x) = delta_y(x)
    ia = (0, a)
    work = 0
    live = [(z, cz) for z, cz in c if cz != (0, 0)]
    # (cr + i ci)(wr + i wi) = (k1 - (cr + ci) wi) + i (k1 + (ci - cr) wr), k1 = cr (wr + wi)
    live3 = [(z, cz[0], cz[0] + cz[1], cz[1] - cz[0]) for z, cz in live]
    wc = _weight(max((_bits(cz) for _, cz in live), default=0))
    wbits = 1
    for k in range(1, N + 1):
        if len(W) > ENVELOPE_SITES:
            envelope = False
        work += len(W) * len(c) * _weight(wbits) * wc
        if not envelope and work > OUTSIDE_WORK:
            raise _over_budget(f"{OUTSIDE_WORK} weighted site-hop products")
        nxt = {}
        for s, (wr, wi) in W.items():              # W_k(s + z) += c(z) * W_{k-1}(s), 3 multiplications each
            ws = wr + wi
            for z, cr, cpi, cmr in live3:
                t = _shift(s, z)
                k1 = cr * ws
                pr, pi = k1 - (cpi * wi), k1 + (cmr * wr)
                q = nxt.get(t)
                nxt[t] = (pr, pi) if q is None else (q[0] + pr, q[1] + pi)
        W = {s: w for s, w in nxt.items() if w != (0, 0)}
        if W:
            wbits = max(_bits(w) for w in W.values())
            if not envelope and len(W) * wbits > OUTSIDE_BITS:
                raise _over_budget(f"{OUTSIDE_BITS} bits held")
        wk = W.get(x, (0, 0))
        f = b * D * k                              # A_k(x) = (b D k) A_{k-1}(x) + (i a)^k W_k(x)
        p = gmul(gpow(ia, k), wk)
        A = (f * A[0] + p[0], f * A[1] + p[1])
    return A


def radius(v):
    """r = (|t| M')^(N+1) / (N+1)!, M' = sum (|re| + |im|), exactly."""
    Mp = sum((abs(re) + abs(im) for _, re, im in v["hops"]), F(0))
    return (abs(v["t"]) * Mp) ** (v["degree"] + 1) / factorial(v["degree"] + 1)


def centre_and_radius(v, envelope=None):
    """(Re P, Im P, r) exactly, for validated values `v` (d, hops as (z, re, im), t, degree, source, target), by the
    exact recurrence. `envelope` defaults to `in_envelope(v)`; R.Unresolved beyond the budget outside it."""
    hops, t, N = v["hops"], v["t"], v["degree"]
    if envelope is None:
        envelope = in_envelope(v)
    D = common_denominator(hops)
    c = numerators(hops, D)
    a, b = t.numerator, t.denominator              # lowest terms, b > 0 (Fraction)
    A = taylor_numerator(c, D, a, b, v["source"], v["target"], N, envelope)
    den = (b * D) ** N * factorial(N)
    return F(A[0], den), F(A[1], den), radius(v)


def modulus(pr, pi, digits):
    """Rationals L <= |P| <= U with U - L <= 10^-digits (so at most 2 * 10^-digits), by integer square roots,
    rounded outward: L = floor(10^digits |P|) / 10^digits, U = ceil(10^digits |P|) / 10^digits."""
    q = pr * pr + pi * pi
    s = 10**digits
    n_lo = (q.numerator * s * s) // q.denominator
    n_hi = -((-q.numerator * s * s) // q.denominator)
    lo = isqrt(n_lo)                               # floor(sqrt(floor x)) = floor(sqrt x)
    hi = isqrt(n_hi)
    if hi * hi != n_hi:
        hi += 1                                    # ceil(sqrt(ceil x)) = ceil(sqrt x)
    return F(lo, s), F(hi, s)


def enclosures(pr, pi, r, digits):
    """The checker's four enclosures (contract 0.2, section 8), exact rationals."""
    L, U = modulus(pr, pi, digits)
    alo, ahi = max(F(0), L - r), min(F(1), U + r)
    out = {"re": (pr - r, pr + r), "im": (pi - r, pi + r), "amplitude": (alo, ahi), "probability": (alo * alo,
                                                                                                    ahi * ahi)}
    for k, (lo, hi) in out.items():
        if lo > hi:  # impossible if HOP-E holds (|P| - r <= |u| <= 1); never decided against the claim
            raise R.Unresolved(f"hop-entry: the checker's {k} enclosure is empty (lower end above upper end); "
                               "this contradicts statement HOP-E and is a defect of the checker")
    return out


def round_outward(enc, digits):
    """An enclosure rounded outward to `digits` decimal places (contract 0.2, section 8, revision 2, item 5)."""
    s = 10**digits
    lo, hi = enc
    return F((lo.numerator * s) // lo.denominator, s), F(-((-hi.numerator * s) // hi.denominator), s)


def decimal_numeral(q, digits):
    """A multiple of 10^-digits as the shortest finite decimal numeral (an integer when it is one)."""
    n = q * 10**digits
    if n.denominator != 1:
        raise ValueError("not a multiple of 10^-digits")
    n = n.numerator
    sign = "-" if n < 0 else ""
    ip, fp = divmod(abs(n), 10**digits)
    frac = str(fp).rjust(digits, "0").rstrip("0") if digits else ""
    ips = R.int_to_digits(ip)
    if not frac:
        return "0" if ip == 0 else sign + ips
    return f"{sign}{ips}.{frac}"


def recompute_digits(digits):
    return min(2 * digits + 10, RECOMPUTE_CAP)
