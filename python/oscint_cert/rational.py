# SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>
#
# SPDX-License-Identifier: Apache-2.0
"""Exact-rational interval arithmetic: the only arithmetic the certificate checker uses.

An interval is a pair (lo, hi) of fractions.Fraction with lo <= hi. Every function returns an interval that contains
the exact real value for every point of its input intervals. No floating point is used anywhere in this module.
"""
import re
import reprlib
from fractions import Fraction as F
from math import isqrt

Interval = tuple


class Unresolved(Exception):
    """The computation is outside the supported range or budget; the caller reports UNRESOLVED, never a number."""


MAX_NUMERAL = 4000  # a numeral longer than this is beyond the supported range (contract section 2)
_NUM = re.compile(r"-?[0-9]+(?:/[0-9]+|\.[0-9]+)?", re.ASCII)


# The limits are set as attributes: `reprlib.Repr` takes them as keyword arguments only from Python 3.12, and the
# package supports 3.11 (session 21: with keyword arguments the package could not be imported on 3.11).
_REPR = reprlib.Repr()
_REPR.maxlevel = 3
_REPR.maxlist = 6
_REPR.maxdict = 6
_REPR.maxstring = 60
_REPR.maxother = 60
_REPR.maxlong = 60


def show(v) -> str:
    """A short repr of v for a reason: cut, with the length stated, so that a huge or deeply nested value can neither
    inflate a verdict nor exhaust the recursion limit."""
    if isinstance(v, str) and len(v) > 60:
        return repr(v[:60]) + f"... ({len(v)} characters)"
    if isinstance(v, int) and not isinstance(v, bool) and v.bit_length() > 1000:
        return f"<an integer of {v.bit_length()} bits>"
    return _REPR.repr(v)


def numeral_error(s):
    """None if s is a well-formed numeral of contract section 2 (whatever its length), else the reason. Purely
    lexical: no integer is built, so a numeral of any length costs time linear in its length."""
    if isinstance(s, bool) or not isinstance(s, str):
        return f"expected a string, got {type(s).__name__}"
    if not _NUM.fullmatch(s):
        return f"not an exact rational: {show(s)}"
    num, slash, den = s.partition("/")
    if slash and den.count("0") == len(den):
        return "zero denominator"
    return None


def numeral_sign(s: str) -> int:
    """The sign (-1, 0 or 1) of a well-formed numeral, read off its digits."""
    num = s.partition("/")[0]
    if num.count("0") + num.count("-") + num.count(".") == len(num):
        return 0
    return -1 if num.startswith("-") else 1


def _magnitude_key(s: str):
    """For an integer or decimal numeral without sign: a key whose order is the order of the values."""
    ip, _, fp = s.partition(".")
    ip = ip.lstrip("0")
    return (len(ip), ip, fp.rstrip("0"))


def compare_numerals(s: str, t: str, budget: int = MAX_NUMERAL):
    """-1, 0 or 1 as the value of s is below, equal to or above that of t (both well-formed); None if that cannot be
    decided within the budget (contract 0.2, section 2, step 3 as corrected on 2026-11-29): at least one of the two
    is a fraction, at least one is longer than `budget` characters, and the signs are equal and nonzero."""
    a, b = numeral_sign(s), numeral_sign(t)
    if a != b or a == 0:
        return (a > b) - (a < b)
    if len(s) <= budget and len(t) <= budget:
        x, y = parse_rational(s), parse_rational(t)
        return (x > y) - (x < y)
    if "/" in s or "/" in t:
        return None
    c = (_magnitude_key(s.lstrip("-")) > _magnitude_key(t.lstrip("-"))) - \
        (_magnitude_key(s.lstrip("-")) < _magnitude_key(t.lstrip("-")))
    return -c if a < 0 else c


def digits_to_int(d: str) -> int:
    """int(d) for a string of ASCII digits, independent of the interpreter's limit on integer-string conversion
    (sys.set_int_max_str_digits, at least 640): long strings are converted in halves."""
    if len(d) <= 600:
        return int(d)
    h = len(d) // 2
    return digits_to_int(d[:-h]) * 10**h + digits_to_int(d[-h:])


def parse_rational(s) -> F:
    """Parse an exact rational written as "-?D+", "-?D+/D+" (nonzero denominator) or "-?D+.D+", ASCII digits only
    (contract section 2). No leading "+", no spaces, no exponent, no sign on the denominator. A JSON integer is
    accepted where the caller passes one. A malformed numeral raises ValueError whatever its length (contract
    section 5: rule 1 decides); a well-formed one longer than MAX_NUMERAL characters raises Unresolved."""
    if isinstance(s, bool) or not isinstance(s, (str, int)):
        raise ValueError(f"expected a string or integer, got {type(s).__name__}")
    if isinstance(s, int):
        return F(s)
    err = numeral_error(s)
    if err is not None:
        raise ValueError(err)
    if len(s) > MAX_NUMERAL:
        raise Unresolved(f"numeral longer than {MAX_NUMERAL} characters")
    neg = s.startswith("-")
    body = s[1:] if neg else s
    if "/" in body:
        num, _, den = body.partition("/")
        q = F(digits_to_int(num), digits_to_int(den))
    elif "." in body:
        ip, _, fp = body.partition(".")
        q = F(digits_to_int(ip + fp), 10 ** len(fp))
    else:
        q = F(digits_to_int(body))
    return -q if neg else q


def int_to_digits(n: int) -> str:
    """str(n), independent of the interpreter's limit on integer-string conversion (long integers in halves)."""
    if n < 0:
        return "-" + int_to_digits(-n)
    if n.bit_length() <= 1900:  # below 600 decimal digits
        return str(n)
    h = (n.bit_length() * 30103 // 100000) // 2
    hi, lo = divmod(n, 10**h)
    return int_to_digits(hi) + int_to_digits(lo).rjust(h, "0")


def fmt(q: F) -> str:
    return int_to_digits(q.numerator) if q.denominator == 1 else \
        f"{int_to_digits(q.numerator)}/{int_to_digits(q.denominator)}"


def round_out(a, digits: int):
    """The interval rounded outward to multiples of 10^-digits (bounded size for printing)."""
    s = 10**digits
    lo = F((a[0].numerator * s) // a[0].denominator, s)
    hi = F(-((-a[1].numerator * s) // a[1].denominator), s)
    return (lo, hi)


def iv(q) -> Interval:
    q = F(q)
    return (q, q)


def add(a, b):
    return (a[0] + b[0], a[1] + b[1])


def sub(a, b):
    return (a[0] - b[1], a[1] - b[0])


def mul(a, b):
    ps = (a[0] * b[0], a[0] * b[1], a[1] * b[0], a[1] * b[1])
    return (min(ps), max(ps))


def inv(a):
    if a[0] <= 0 <= a[1]:
        raise Unresolved("division by an interval containing zero")
    return (1 / a[1], 1 / a[0])


def div(a, b):
    return mul(a, inv(b))


def ipow(a, n: int):
    if n < 0:
        return inv(ipow(a, -n))
    # LS-D raises a nonnegative interval to the dimension. Every product then takes its
    # extrema at matching endpoints. Power them exactly to avoid comparing large fractions.
    if (type(n) is int and 1 <= n <= 64 and type(a) is tuple and len(a) == 2
            and all(type(q) is F and type(q.numerator) is int and type(q.denominator) is int for q in a)
            and 0 <= a[0] <= a[1]):
        return (a[0] ** n, a[1] ** n)
    r = iv(1)
    for _ in range(n):
        r = mul(r, a)
    return r


def iabs(a):
    if a[0] >= 0:
        return a
    if a[1] <= 0:
        return (-a[1], -a[0])
    return (F(0), max(-a[0], a[1]))


def contains(outer, inner) -> bool:
    return outer[0] <= inner[0] and inner[1] <= outer[1]


def disjoint(a, b) -> bool:
    return a[1] < b[0] or b[1] < a[0]


def _iroot(n: int, k: int) -> int:
    """floor(n ** (1/k)) for integers n >= 0, k >= 1."""
    if n < 2:
        return n
    x = 1 << ((n.bit_length() + k - 1) // k)
    while True:
        y = ((k - 1) * x + n // x ** (k - 1)) // k
        if y >= x:
            break
        x = y
    while x**k > n:
        x -= 1
    while (x + 1) ** k <= n:
        x += 1
    return x


def root(a, k: int, digits: int):
    """Enclosure of the k-th root of a non-negative interval, to about `digits` decimal digits after the point, and
    to at least `digits` significant digits when the radicand is below 1."""
    if a[0] < 0:
        raise Unresolved("root of a negative number")
    extra = 0
    if 0 < a[0] < 1:  # a small radicand: keep `digits` significant digits, so that the lower end stays positive
        extra = ((a[0].denominator.bit_length() - a[0].numerator.bit_length()) * 30103 // 100000) // k + 2
    s = 10 ** (digits + extra)

    def lo(q):
        return F(_iroot((q.numerator * s**k) // q.denominator, k), s)

    def hi(q):
        n = -((-q.numerator * s**k) // q.denominator)  # ceiling
        r = _iroot(n, k)
        return F(r if r**k == n else r + 1, s)

    return (lo(a[0]), hi(a[1]))


def sqrt(a, digits: int):
    if a[0] < 0:
        raise Unresolved("square root of a negative number")
    s = 10**digits
    lo = F(isqrt((a[0].numerator * s * s) // a[0].denominator), s)
    n = -((-a[1].numerator * s * s) // a[1].denominator)  # ceiling
    r = isqrt(n)
    return (lo, F(r if r * r == n else r + 1, s))


def _arctan_inv(m: int, terms: int):
    """Enclosure of arctan(1/m), m >= 2, from the alternating series: consecutive partial sums bracket the value."""
    s = F(0)
    for j in range(terms):
        s += F((-1) ** j, (2 * j + 1) * m ** (2 * j + 1))
    nxt = F((-1) ** terms, (2 * terms + 1) * m ** (2 * terms + 1))
    return (min(s, s + nxt), max(s, s + nxt))


def pi(digits: int):
    """Enclosure of pi by Machin's formula pi = 16 arctan(1/5) - 4 arctan(1/239)."""
    t5 = digits * 10 // 14 + 3  # 5^(-2j) gains about 1.4 digits per term
    t239 = digits * 10 // 47 + 3
    a, b = _arctan_inv(5, t5), _arctan_inv(239, t239)
    return sub(mul(iv(16), a), mul(iv(4), b))


def _sincos_point(x: F, digits: int):
    """Enclosures of sin x and cos x at a rational x with |x| <= 2, by Taylor series with the alternating remainder."""
    if abs(x) > 2:
        raise Unresolved("internal: argument reduction failed")
    tol = F(1, 10 ** (digits + 2))
    x2 = x * x
    # terms decrease in modulus from the start when |x| <= 2 for cos beyond j = 1 and for sin beyond j = 1; we sum
    # until the next term is below tol and at least 4 terms were taken, then bracket by one further term.
    s, c = F(0), F(0)
    ts, tc = x, F(1)
    j = 0
    while True:
        s += ts
        c += tc
        nts = -ts * x2 / ((2 * j + 2) * (2 * j + 3))
        ntc = -tc * x2 / ((2 * j + 1) * (2 * j + 2))
        j += 1
        if j >= 4 and abs(nts) <= tol and abs(ntc) <= tol:
            break
        ts, tc = nts, ntc
    return ((min(s, s + nts), max(s, s + nts)), (min(c, c + ntc), max(c, c + ntc)))


def sincos(x: F, digits: int):
    """Enclosures (sin x, cos x) at a rational point x with |x| <= 64, by halving the argument and doubling."""
    if abs(x) > 64:
        raise Unresolved("trigonometric argument above 64 in modulus")
    k = 0
    y = x
    while abs(y) > 1:
        y /= 2
        k += 1
    p = digits + 2 * k + 4
    s, c = _sincos_point(y, p - 2)
    # Each enclosure is rounded outward to multiples of 10^-p, so the fractions stay of bounded size (without this the
    # denominators square at every doubling). A doubling multiplies the width by at most 4 and the rounding adds
    # 2 * 10^-p, so k <= 6 doublings lose fewer than 2k + 2 digits.
    s, c = round_out(s, p), round_out(c, p)
    for _ in range(k):
        s, c = mul(mul(iv(2), s), c), sub(mul(c, c), mul(s, s))
        s, c = round_out(s, p), round_out(c, p)
        s = (max(s[0], F(-1)), min(s[1], F(1)))
        c = (max(c[0], F(-1)), min(c[1], F(1)))
    return s, c
