# SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>
#
# SPDX-License-Identifier: Apache-2.0
"""Hypothesis checker for one-dimensional trigonometric-polynomial phases.

A phase is omega(k) = sum_j amp_j * fn_j(freq_j * k), fn in {cos, sin}, amp rational, freq integer. The checker
decides, with exact rational interval arithmetic only, whether |omega^(order)(k)| >= mu on [a, b], the hypothesis of
the k-th derivative van der Corput statement S1.k:
  PASS        every point of [a, b] satisfies it (a finite subdivision, each piece certified);
  FAIL        a rational point k0 in [a, b] with |omega^(order)(k0)| < mu is exhibited (certified);
  UNRESOLVED  neither was established within the subdivision budget.

When the bisection gives UNRESOLVED, a second search for a violation follows (`_search_violation`, added in 0.3.0 for
finding L-4): the derivative is evaluated at the end points and on a grid, and a certified sign change between two
grid points is narrowed by bisection to a rational point where |omega^(order)| < mu is certified. It can only turn an
UNRESOLVED into a FAIL with an exhibited point, under the same criterion as the bisection's FAIL; it never runs when
the bisection decided, so PASS is untouched.
"""
from fractions import Fraction as F

from . import rational as R


MAX_TERMS = 64
MAX_FREQ = 1000
_INT_BOUND = 10**300  # a JSON integer of more than 300 digits is malformed (contract section 2)


def phase_error(terms):
    """Structure (contract section 4, REJECTED column): None if every term is well-formed, else the first defect.
    Every term is examined, whatever the number of terms or the size of the frequencies: a malformed term anywhere
    wins over an unsupported count or frequency (contract section 5, rule 1 before rule 2)."""
    if not isinstance(terms, list) or not terms:
        return "phase: a non-empty list of terms is required"
    for t in terms:
        if not isinstance(t, dict) or set(t) != {"amp", "freq", "fn"} or t["fn"] not in ("cos", "sin"):
            return "phase term: exactly amp, freq, fn; fn must be 'cos' or 'sin'"
        f = t["freq"]
        if isinstance(f, bool) or not isinstance(f, int) or not -_INT_BOUND < f < _INT_BOUND:
            return "phase term: freq must be an integer, of at most 300 digits"
        if not isinstance(t["amp"], str):
            return "phase term: amp must be a string"
        err = R.numeral_error(t["amp"])
        if err is not None:
            return f"phase term amp: {err}"
    return None


def phase_range(terms):
    """Supported range (contract section 4, UNRESOLVED column), for a phase that passed `phase_error`: raises
    Unresolved for more than 64 terms, a frequency above 1000 in modulus or an amplitude of more than 4000
    characters."""
    if len(terms) > MAX_TERMS:
        raise R.Unresolved("phase: more than 64 terms")
    for t in terms:
        if abs(t["freq"]) > MAX_FREQ:
            raise R.Unresolved("phase term: |freq| above 1000")
        if len(t["amp"]) > R.MAX_NUMERAL:
            raise R.Unresolved(f"phase term amp: numeral longer than {R.MAX_NUMERAL} characters (computation budget)")


def parse_phase(terms):
    """The terms as (amp, freq, fn) tuples: structure first (ValueError), then the supported range (Unresolved)."""
    err = phase_error(terms)
    if err is not None:
        raise ValueError(err)
    phase_range(terms)
    return [(R.parse_rational(t["amp"]), t["freq"], t["fn"]) for t in terms]


def derivative(terms, order: int):
    """The terms of the order-th derivative (exact)."""
    out = []
    for amp, f, fn in terms:
        a, g = amp, fn
        for _ in range(order):
            if g == "cos":
                a, g = -a * f, "sin"
            else:
                a, g = a * f, "cos"
        if a != 0:
            out.append((a, f, g))
    return out


def eval_point(terms, k: F, digits: int):
    acc = R.iv(0)
    for amp, f, fn in terms:
        s, c = R.sincos(f * k, digits)
        acc = R.add(acc, R.mul(R.iv(amp), c if fn == "cos" else s))
    return acc


def lipschitz(terms) -> F:
    """A bound for the modulus of the derivative of the trigonometric polynomial, valid everywhere."""
    return sum((abs(amp) * abs(f) for amp, f, _ in terms), F(0))


def check_lower_bound(terms, order: int, a: F, b: F, mu: F, digits: int = 20, max_pieces: int = 4096):
    """Decide |omega^(order)| >= mu on [a, b]. Returns (status, detail)."""
    if not (a <= b) or mu <= 0 or order < 0 or order > 16:
        raise ValueError("need a <= b, mu > 0, 0 <= order <= 16")
    if max(abs(a), abs(b)) * max((abs(f) for _, f, _ in terms), default=1) > 64:
        return "UNRESOLVED", {"reason": "frequency times interval end above 64"}
    if len(terms) > 8:
        max_pieces = max(64, max_pieces * 8 // len(terms))  # the work per piece grows with the number of terms
    d = derivative(terms, order)
    L = lipschitz(d)
    stack = [(a, b)]
    pieces = []
    while stack:
        u, v = stack.pop()
        m = (u + v) / 2
        val = eval_point(d, m, digits)
        av = R.iabs(val)
        if av[1] < mu:
            shown = R.round_out(val, 30)  # bounded size for printing; still an enclosure
            return "FAIL", {"point": R.fmt(m), "value_enclosure": [R.fmt(shown[0]), R.fmt(shown[1])]}
        lower = av[0] - L * (v - u) / 2  # mean value inequality around the midpoint
        if lower >= mu:
            pieces.append((u, v))
            continue
        if len(pieces) + len(stack) + 2 > max_pieces or v - u < F(1, 10 ** (digits - 2)):
            found = _search_violation(d, a, b, mu, digits)
            if found is not None:
                return found
            return "UNRESOLVED", {"reason": "subdivision budget exhausted", "near": R.fmt(m)}
        stack.append((u, m))
        stack.append((m, v))
    pieces.sort()
    return "PASS", {"pieces": len(pieces), "lipschitz": _fmt_upper(L)}


SEARCH_GRID = 64        # intervals of the grid on which a sign change is sought
SEARCH_STEPS = 600      # bisection steps on a sign change
SEARCH_MAX_DIGITS = 400  # working precision cap of the search
SEARCH_BUDGET = 3000    # work of the search, in term evaluations at 24 digits (cost taken as (digits/24)^2 each)


class _Budget:
    __slots__ = ("left",)

    def __init__(self, units):
        self.left = units

    def spend(self, terms, digits):
        """False (and nothing evaluated) if an evaluation of `terms` terms at `digits` digits exceeds the budget."""
        cost = len(terms) * max(1, (digits * digits) // (24 * 24))
        if cost > self.left:
            return False
        self.left -= cost
        return True


def _classify(d, k: F, mu: F, start: int, budget: _Budget):
    """("small", enclosure) if |d(k)| < mu is certified; (+1 or -1, enclosure) if d(k) is certified nonzero with that
    sign and not small; None if the precision cap or the work budget is reached first. The precision starts at
    `start` digits and doubles."""
    dg = start
    while dg <= SEARCH_MAX_DIGITS:
        if not budget.spend(d, dg):
            return None
        val = eval_point(d, k, dg)
        if R.iabs(val)[1] < mu:
            return "small", val
        if val[0] > 0:
            return 1, val
        if val[1] < 0:
            return -1, val
        dg *= 2
    return None


def _start_digits(d, mu: F, digits: int) -> int:
    """Enough decimal digits that an enclosure of d(k) is narrower than mu: sum |amp| / mu, in digits, plus 10."""
    ratio = sum((abs(amp) for amp, _, _ in d), F(0)) / mu
    mag = max(0, (ratio.numerator.bit_length() - ratio.denominator.bit_length() + 1) * 30103 // 100000)
    return max(digits, mag + 10)


def _fail(k: F, val):
    shown = R.round_out(val, 30)
    return "FAIL", {"point": R.fmt(k), "value_enclosure": [R.fmt(shown[0]), R.fmt(shown[1])]}


def _search_violation(d, a: F, b: F, mu: F, digits: int):
    """A FAIL (status, detail) with a rational point of [a, b] where |d| < mu is certified, or None. Sound: the point
    is returned only when the enclosure of |d| there lies below mu (the bisection's criterion). The end points and a
    grid are evaluated; between two grid points with certified opposite signs, d has a zero (it is continuous), and
    bisection on the sign narrows to a point where |d| < mu."""
    if not d:  # the derivative is identically 0: any point fails (mu > 0)
        return _fail(a, (F(0), F(0)))
    start = _start_digits(d, mu, digits)
    if start > SEARCH_MAX_DIGITS:
        return None
    budget = _Budget(SEARCH_BUDGET)
    n = SEARCH_GRID if b > a else 0
    order = [0, n] + list(range(1, n))  # the end points first
    signs = {}
    for i in (order if n else [0]):
        if budget.left <= 0:
            return None
        k = a + (b - a) * F(i, n) if n else a
        c = _classify(d, k, mu, start, budget)
        if c is None:
            continue
        if c[0] == "small":
            return _fail(k, c[1])
        signs[i] = c[0]
    known = sorted(signs)
    for i, j in zip(known, known[1:]):
        if signs[i] != signs[j]:
            return _narrow(d, a + (b - a) * F(i, n), a + (b - a) * F(j, n), signs[i], mu, start, budget)
    return None


def _narrow(d, u: F, v: F, su: int, mu: F, start: int, budget: _Budget):
    """d(u) has sign su and d(v) the other: bisect until a midpoint with certified |d| < mu (or give up: None)."""
    for _ in range(SEARCH_STEPS):
        m = (u + v) / 2
        c = _classify(d, m, mu, start, budget)
        if c is None:
            return None
        if c[0] == "small":
            return _fail(m, c[1])
        if c[0] == su:
            u = m
        else:
            v = m
    return None


def _fmt_upper(q: F) -> str:
    """q exactly when it is short, else rounded up to 30 decimal digits (still an upper bound): an exact sum of
    amplitudes with long coprime denominators can exceed the interpreter's integer-printing limit (found
    2026-11-29: a valid certificate came out REJECTED as malformed)."""
    if q.numerator.bit_length() <= 3000 and q.denominator.bit_length() <= 3000:
        return R.fmt(q)
    return R.fmt(R.round_out((q, q), 30)[1])


def vdc_constant(order: int) -> F:
    """The constant of S1.k: 5 * 2^(k-1) - 2 for k >= 2."""
    if order < 2:
        raise ValueError("S1.k needs k >= 2")
    return F(5 * 2 ** (order - 1) - 2)


def vdc_bound(order: int, mu: F, t: F, digits: int = 20):
    """Enclosure of c_k (t mu)^(-1/k): the S1.k bound for the phase t*omega + (any linear term), amplitude 1 on the
    interval (ampNorm = 1), when |omega^(k)| >= mu there and t > 0."""
    if t <= 0:
        raise ValueError("t must be positive")
    r = R.root(R.iv(t * mu), order, digits + 2)
    return R.div(R.iv(vdc_constant(order)), r)
