# SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>
#
# SPDX-License-Identifier: Apache-2.0
"""A typed front end for the development residual evaluator (EXPERIMENTAL; development calculation only).

Not part of the checker and not exported from `oscint_cert`: import it as `oscint_cert.trajectory`. It issues no
verdict, no certificate and no status of the certificate contract. Every number it reports is a development
calculation: the radius it uses is one of the two radii of the residual evaluator (docs/dev/residual-evaluator-spec.md,
specification version 0), whose reading as a bound on ||u(t) - V(1)|| is the paper derivation of the spec's appendix A
(the global-residual mathematics RES-G of the ledger), which is NOT a proved statement of this repository. Nothing
derived from it here (an amplitude disk, a probability interval, a tolerance check) is a proved or a machine-checked
bound.

What it does, in order:

    typed model (oscint_cert.model.InfiniteStencil) + exact time + exact datum + candidate {site: [c_0, ..., c_N]}
      -> build_request -> TrajectoryRequest -> .to_bytes(): the input of "oscint-residual-input/0"
      -> evaluate_trajectory: oscint_cert.residual.evaluate on those bytes, in process (the frozen evaluator; no
         arithmetic of the residual is done here) -> TrajectoryResult

Conventions (those of the spec, section 1): u' = iHu with (Hg)(x) = sum_z h(z) g(x - z); a physical Hamiltonian of
i psi' = H_phys psi enters only through `oscint_cert.model.from_physical_hamiltonian` (h = -h_phys). The candidate is
V(s) = sum_j s^j v_j in the normalized time s in [0, 1], approximating u(s t); V(1) approximates u(t). The evaluator
computes the residual V' - i t H V on the whole infinite lattice, exterior sites included; this module never touches
the residual and never drops a site.

Exactness rules:
- Physical inputs (the hopping, the time, the datum) must be exact: an `ExactRational`, a built-in or other integral
  number (never a bool), a `fractions.Fraction`, or a numeral string of the spec ("7/2", "-0.25", "3"). A float is
  refused unless `allow_binary_float=True` is passed, and then it is taken at its exact binary value (never rounded).
  The hopping is an `InfiniteStencil`, whose constructors refuse floats outright.
- Candidate coefficients may come from floating point, since the residual is recomputed exactly from whatever
  candidate is given: a float needs an explicit `FloatConversion` ("exact-binary": `Fraction(x)` exactly; or
  "rational-approx(max_denominator=K)": `Fraction(x).limit_denominator(K)`). Without one a float is refused.
- Always refused: NaN and infinities, bools (also NumPy's), `decimal.Decimal`, NumPy floats that binary64 cannot hold
  exactly (long double), 0-d arrays, and ambiguous shapes. A Gaussian value is a 2-tuple `(re, im)` or a complex
  number; the coefficients of one site are a list (or a 1-D NumPy array), never a tuple (a tuple is a Gaussian).
- Sites are `oscint_cert.model.Site`, tuples of ints, or (for d = 1 only) ints. Two keys naming the same site are
  refused, never summed.

Canonical bytes: `json.dumps` of the seven keys in the order format, d, hops, t, datum, candidate, digits (default
separators, ASCII), then a line feed; numerals in canonical form ("n" or "n/m", lowest terms); hops in the stencil's
order; datum entries and the entries of each coefficient sorted by site, zero values omitted (inert, spec 2.2). These
are the conventions of the frozen fixtures, which the tests regenerate byte for byte.

NumPy is never imported; NumPy values are recognised by duck typing only.
"""
from __future__ import annotations

import json
import math
import numbers
from collections.abc import Mapping
from dataclasses import dataclass
from fractions import Fraction
from math import isqrt
from typing import Optional, Union

from . import residual as _R
from .model import ExactRational, InexactNumberError, InfiniteStencil, ModelError, Site

__all__ = ["TrajectoryInputError", "InexactNumberError", "FloatConversion", "TrajectoryRequest", "build_request",
           "Tolerance", "ToleranceCheck", "AmplitudeBounds", "DevelopmentQuantities", "TrajectoryResult",
           "evaluate_trajectory", "STATUS_DEVELOPMENT", "STATUS_NOT_EVALUATED", "BASIS", "RADIUS_KINDS",
           "TOLERANCE_KINDS", "DEFAULT_SQRT_DIGITS"]

STATUS_DEVELOPMENT = "development-calculation"
STATUS_NOT_EVALUATED = "not-evaluated"
BASIS = ("development calculation: the radius is radius_gram or radius_l1 of the residual evaluator "
         "(docs/dev/residual-evaluator-spec.md, version 0); reading it as a bound on ||u(t) - V(1)|| rests on the "
         "unproved global-residual derivation RES-G (spec appendix A), which no Lean statement of this repository "
         "states; no number here is a proved bound")
RADIUS_KINDS = ("gram", "l1")
TOLERANCE_KINDS = ("probability-width", "amplitude-radius")
DEFAULT_SQRT_DIGITS = 30
MAX_SQRT_DIGITS = 200

Gauss = tuple[Fraction, Fraction]
_ZERO = Fraction(0)


class TrajectoryInputError(ModelError):
    """An input this module refuses before anything reaches the evaluator (a ValueError; never a verdict)."""


# ---- numbers ----

def _is_boolish(v) -> bool:
    t = type(v)
    return isinstance(v, bool) or (t.__module__ == "numpy" and t.__name__ in ("bool_", "bool"))


def _is_ndarray(v) -> bool:
    t = type(v)
    return t.__module__ == "numpy" and t.__name__ == "ndarray"


def _is_float_like(v) -> bool:
    """A real floating-point number: float, a NumPy floating scalar, ... (numbers.Real but not Integral, Fraction)."""
    return isinstance(v, float) or (isinstance(v, numbers.Real) and not isinstance(v, (numbers.Integral, Fraction)))


def _is_complex_like(v) -> bool:
    return isinstance(v, numbers.Complex) and not isinstance(v, numbers.Real)


def _binary_value(v, what: str) -> Fraction:
    """The exact value of a finite binary64 number; NaN, infinities and values binary64 cannot hold are refused."""
    try:
        x = float(v)
    except (TypeError, ValueError, OverflowError) as e:
        raise InexactNumberError(f"{what}: not convertible to binary64: {e}") from None
    if not math.isfinite(x):
        raise InexactNumberError(f"{what}: NaN or infinity is refused")
    if x != v:  # a NumPy long double, say: float() would round it
        raise InexactNumberError(f"{what}: a {type(v).__name__} that binary64 cannot hold exactly is refused")
    return Fraction(x)


def _exact_real(v, what: str) -> Fraction:
    """An exact real (ExactRational, integral number, Fraction, numeral string); anything else raises."""
    if _is_boolish(v):
        raise InexactNumberError(f"{what}: a bool is not a number here")
    if type(v) is ExactRational:
        return v.to_fraction()
    if isinstance(v, Fraction):
        if type(v.numerator) is not int or type(v.denominator) is not int:
            raise InexactNumberError(f"{what}: a Fraction whose parts are not built-in int")
        return Fraction(v.numerator, v.denominator)
    if isinstance(v, numbers.Integral):
        return Fraction(int(v))
    if type(v) is str:
        if not _R.numeral_well_formed(v):
            raise TrajectoryInputError(f"{what}: {v[:40]!r} is not a numeral (-?D+, -?D+/D+ or -?D+.D+)")
        try:
            return _R.numeral_value(v)
        except _R.InputError as e:
            raise TrajectoryInputError(f"{what}: {e.reason}") from None
    raise InexactNumberError(f"{what}: not an exact number: {type(v).__name__} (use an int, a fractions.Fraction, "
                             "an ExactRational or a numeral string such as \"7/2\" or \"0.25\")")


@dataclass(frozen=True)
class FloatConversion:
    """How a floating-point candidate coefficient becomes exact. Make it with `FloatConversion.exact_binary()` or
    `FloatConversion.rational_approx(max_denominator)`; `str()` gives "exact-binary" or
    "rational-approx(max_denominator=K)". Only candidate coefficients are converted: the residual of the resulting
    exact candidate is recomputed in full by the evaluator, so rounding the candidate changes the candidate, not the
    correctness of the numbers computed for it."""
    kind: str
    max_denominator: Optional[int] = None

    def __post_init__(self):
        if self.kind == "exact-binary":
            if self.max_denominator is not None:
                raise TrajectoryInputError("exact-binary takes no max_denominator")
        elif self.kind == "rational-approx":
            k = self.max_denominator
            if type(k) is not int or k < 1:
                raise TrajectoryInputError("rational-approx needs max_denominator, a built-in int >= 1")
        else:
            raise TrajectoryInputError(f"unknown float conversion {self.kind!r} (exact-binary or rational-approx)")

    @classmethod
    def exact_binary(cls) -> FloatConversion:
        return cls("exact-binary")

    @classmethod
    def rational_approx(cls, max_denominator: int) -> FloatConversion:
        return cls("rational-approx", max_denominator)

    def convert(self, v, what: str) -> Fraction:
        x = _binary_value(v, what)
        return x if self.kind == "exact-binary" else x.limit_denominator(self.max_denominator)

    def __str__(self) -> str:
        if self.kind == "exact-binary":
            return "exact-binary"
        return f"rational-approx(max_denominator={self.max_denominator})"


class _Counter:
    def __init__(self):
        self.floats = 0
        self.approximated = 0


def _real(v, what: str, conv: Optional[FloatConversion], counter: _Counter, flag_hint: str) -> Fraction:
    if _is_float_like(v) and not _is_boolish(v):
        if conv is None:
            raise InexactNumberError(f"{what}: a {type(v).__name__} is refused here ({flag_hint})")
        q = conv.convert(v, what)
        counter.floats += 1
        if q != _binary_value(v, what):
            counter.approximated += 1
        return q
    return _exact_real(v, what)


def _gauss(v, what: str, conv: Optional[FloatConversion], counter: _Counter, flag_hint: str) -> Gauss:
    """A Gaussian rational from a 2-tuple (re, im), a complex number, or a real; lists and arrays are ambiguous."""
    if type(v) is tuple:
        if len(v) != 2:
            raise TrajectoryInputError(f"{what}: a Gaussian value is a 2-tuple (re, im), not a tuple of {len(v)}")
        return (_real(v[0], what + ".re", conv, counter, flag_hint),
                _real(v[1], what + ".im", conv, counter, flag_hint))
    if _is_complex_like(v):
        if conv is None:
            raise InexactNumberError(f"{what}: a {type(v).__name__} has floating-point parts ({flag_hint}); "
                                     "or give an exact (re, im) tuple")
        return (_real(v.real, what + ".re", conv, counter, flag_hint),
                _real(v.imag, what + ".im", conv, counter, flag_hint))
    if isinstance(v, (list, dict, set, frozenset)) or _is_ndarray(v):
        raise TrajectoryInputError(f"{what}: a {type(v).__name__} is ambiguous as a value (a Gaussian value is a "
                                   "2-tuple (re, im))")
    return (_real(v, what, conv, counter, flag_hint), _ZERO)


# ---- sites ----

def _site(key, d: int, what: str) -> tuple[int, ...]:
    if type(key) is Site:
        s = key
    elif type(key) is tuple:
        try:
            s = Site.of(key, d)
        except ModelError as e:
            raise TrajectoryInputError(f"{what}: {e}") from None
    elif isinstance(key, numbers.Integral) and not _is_boolish(key) and d == 1:
        s = Site((int(key),))
    else:
        raise TrajectoryInputError(f"{what}: a site is a Site, a tuple of {d} ints, or (d = 1) an int; not "
                                   f"{type(key).__name__}")
    if s.d != d:
        raise TrajectoryInputError(f"{what}: {s.d} coordinates, the stencil has d = {d}")
    return s.coords


def _pairs(table, what: str):
    """(key, value) pairs of a mapping or of a list/tuple of 2-tuples (which may repeat a key: then refused)."""
    if isinstance(table, Mapping):
        return list(table.items())
    if type(table) in (list, tuple):
        out = []
        for n, p in enumerate(table):
            if type(p) is not tuple or len(p) != 2:
                raise TrajectoryInputError(f"{what}[{n}]: a (site, value) 2-tuple is required")
            out.append(p)
        return out
    raise TrajectoryInputError(f"{what}: a mapping {{site: value}} or a list of (site, value) pairs is required, not "
                               f"{type(table).__name__}")


def _coefficient_list(v, what: str) -> list:
    if type(v) is list:
        return list(v)
    if _is_ndarray(v):
        if v.ndim != 1:
            raise TrajectoryInputError(f"{what}: a NumPy array of the coefficients must be 1-D, not {v.ndim}-D")
        return list(v)  # NumPy scalars, element by element (never .tolist(), which rounds a long double)
    raise TrajectoryInputError(f"{what}: the coefficients of a site are a list [c_0, ..., c_N] (or a 1-D NumPy array), "
                               f"not {type(v).__name__} (a tuple is a Gaussian value (re, im))")


def _format(q: Fraction) -> str:
    """A canonical numeral of the spec: "n" or "n/m" in lowest terms, with a sign."""
    sign = "-" if q < 0 else ""
    return sign + _R.format_rational(abs(q))


def _entries(table, key: str) -> list:
    return [{key: list(x), "re": _format(a), "im": _format(b)} for x, (a, b) in table]


# ---- the request ----

@dataclass(frozen=True)
class TrajectoryRequest:
    """One exact request of "oscint-residual-input/0", made by `build_request`. `datum` lists (site, (re, im)) by
    site, zero values omitted; `candidate[j]` likewise for v_j. `candidate_conversion` records how floats in the
    candidate were converted ("exact" when there were none), `float_values` how many float components were converted
    and `approximated_values` how many of those `rational-approx` changed."""
    stencil: InfiniteStencil
    t: Fraction
    datum: tuple[tuple[tuple[int, ...], Gauss], ...]
    candidate: tuple[tuple[tuple[tuple[int, ...], Gauss], ...], ...]
    digits: int
    candidate_conversion: str = "exact"
    float_values: int = 0
    approximated_values: int = 0

    def __post_init__(self):
        if type(self.stencil) is not InfiniteStencil:
            raise TrajectoryInputError("stencil must be an InfiniteStencil (oscint_cert.model)")
        if type(self.t) is not Fraction:
            raise TrajectoryInputError("t must be a Fraction (use build_request)")
        if type(self.digits) is not int or not 0 <= self.digits <= _R.MAX_DIGITS:
            raise TrajectoryInputError(f"digits: a built-in int between 0 and {_R.MAX_DIGITS} is required")
        if type(self.datum) is not tuple or type(self.candidate) is not tuple or not self.candidate:
            raise TrajectoryInputError("datum and candidate must be tuples, the candidate not empty "
                                       "(use build_request)")

    @property
    def d(self) -> int:
        return self.stencil.d

    @property
    def degree(self) -> int:
        return len(self.candidate) - 1

    def to_json(self) -> dict:
        return {"format": _R.INPUT_FORMAT, "d": self.stencil.d,
                "hops": [{"z": list(h.offset), "re": h.re.text, "im": h.im.text} for h in self.stencil.hops],
                "t": _format(self.t), "datum": _entries(self.datum, "x"),
                "candidate": [_entries(c, "x") for c in self.candidate], "digits": self.digits}

    def to_bytes(self) -> bytes:
        """The canonical input bytes (see the module docstring)."""
        return (json.dumps(self.to_json()) + "\n").encode("ascii")

    def center(self, site) -> Gauss:
        """V(1, x) = sum_j v_j(x), exactly (0 at a site outside the candidate's support)."""
        x = _site(site, self.d, "site")
        re = im = _ZERO
        for coefficient in self.candidate:
            for y, (a, b) in coefficient:
                if y == x:
                    re += a
                    im += b
        return (re, im)

    def datum_norm_sq(self) -> Fraction:
        return sum((a * a + b * b for _, (a, b) in self.datum), _ZERO)


def build_request(stencil: InfiniteStencil, t, datum, candidate, *, digits: int = 6,
                  degree: Optional[int] = None, float_conversion: Optional[FloatConversion] = None,
                  allow_binary_float: bool = False) -> TrajectoryRequest:
    """A `TrajectoryRequest` from typed data.

    - `stencil`: an `InfiniteStencil` (h of u' = iHu; `from_physical_hamiltonian` for a physical H_phys).
    - `t`: the signed time, exact (see the module docstring).
    - `datum`: {site: value} or [(site, value), ...]; value exact real, (re, im), or (with allow_binary_float) a float
      or complex taken at its exact binary value.
    - `candidate`: {site: [c_0, ..., c_n]} or [(site, [c_0, ...]), ...]: v_j(site) = c_j. Lists shorter than the
      degree are padded with zeros. A float or complex needs `float_conversion`.
    - `degree`: N; default the longest list minus one (required when the candidate is empty).
    - `allow_binary_float`: lets a float in `t` or the datum through at its exact binary value. It does not apply to
      the candidate (use `float_conversion`) nor to the stencil (its model refuses floats).
    Raises TrajectoryInputError or InexactNumberError (both ModelError); the evaluator validates the bytes again."""
    if type(stencil) is not InfiniteStencil:
        raise TrajectoryInputError("stencil must be an InfiniteStencil (oscint_cert.model)")
    if type(allow_binary_float) is not bool:
        raise TrajectoryInputError("allow_binary_float must be True or False")
    if float_conversion is not None and type(float_conversion) is not FloatConversion:
        raise TrajectoryInputError("float_conversion must be None or a FloatConversion")
    if type(digits) is not int or not 0 <= digits <= _R.MAX_DIGITS:
        raise TrajectoryInputError(f"digits: a built-in int between 0 and {_R.MAX_DIGITS} is required")
    d = stencil.d
    physical = FloatConversion.exact_binary() if allow_binary_float else None
    phys_hint = "physical inputs must be exact; pass allow_binary_float=True to take a float at its binary value"
    cand_hint = ("choose float_conversion=FloatConversion.exact_binary() or "
                 "FloatConversion.rational_approx(max_denominator)")
    unused = _Counter()
    t_value = _real(t, "t", physical, unused, phys_hint)

    datum_table: dict[tuple[int, ...], Gauss] = {}
    for n, (key, value) in enumerate(_pairs(datum, "datum")):
        x = _site(key, d, f"datum key {n}")
        if x in datum_table:
            raise TrajectoryInputError(f"datum: the site {list(x)} is given twice")
        datum_table[x] = _gauss(value, f"datum[{list(x)}]", physical, unused, phys_hint)

    counter = _Counter()
    rows: dict[tuple[int, ...], list[Gauss]] = {}
    for n, (key, value) in enumerate(_pairs(candidate, "candidate")):
        x = _site(key, d, f"candidate key {n}")
        if x in rows:
            raise TrajectoryInputError(f"candidate: the site {list(x)} is given twice")
        coeffs = _coefficient_list(value, f"candidate[{list(x)}]")
        rows[x] = [_gauss(c, f"candidate[{list(x)}][{j}]", float_conversion, counter, cand_hint)
                   for j, c in enumerate(coeffs)]
    longest = max((len(r) for r in rows.values()), default=0)
    if degree is None:
        if longest == 0:
            raise TrajectoryInputError("degree: give it explicitly when no site has a coefficient")
        degree = longest - 1
    if type(degree) is not int or not 0 <= degree <= _R.MAX_DEGREE:
        raise TrajectoryInputError(f"degree: a built-in int between 0 and {_R.MAX_DEGREE} is required")
    if longest > degree + 1:
        raise TrajectoryInputError(f"candidate: a site has {longest} coefficients, more than degree + 1 = {degree + 1}")

    def nonzero(items):
        return tuple((x, g) for x, g in sorted(items) if g[0] != 0 or g[1] != 0)

    coefficients = tuple(nonzero((x, r[j]) for x, r in rows.items() if j < len(r)) for j in range(degree + 1))
    return TrajectoryRequest(stencil, t_value, nonzero(datum_table.items()), coefficients, digits,
                             "exact" if counter.floats == 0 else str(float_conversion), counter.floats,
                             counter.approximated)


# ---- the result ----

@dataclass(frozen=True)
class DevelopmentQuantities:
    """The evaluator's output line, as exact numbers (spec section 6; the names are the spec's)."""
    d: int
    degree: int
    digits: int
    residual_sites: int
    exterior_sites: int
    e0sq: Fraction
    residual_sq: tuple[Fraction, ...]
    E: Fraction
    bernstein_sq: tuple[Fraction, ...]
    B2: Fraction
    up_e0: Fraction
    up_E: Fraction
    up_bernstein: tuple[Fraction, ...]
    radius_gram: Fraction
    radius_l1: Fraction


@dataclass(frozen=True)
class Tolerance:
    """A goal checked after the calculation, reported apart from validity. kind "probability-width": the width of
    the probability interval at the queried site; kind "amplitude-radius": the radius R. `value` is exact, > 0."""
    kind: str
    value: Fraction

    def __post_init__(self):
        if self.kind not in TOLERANCE_KINDS:
            raise TrajectoryInputError(f"tolerance kind must be one of {TOLERANCE_KINDS}, not {self.kind!r}")
        v = _exact_real(self.value, "tolerance")  # never a float
        if v <= 0:
            raise TrajectoryInputError("tolerance must be positive")
        object.__setattr__(self, "value", v)


@dataclass(frozen=True)
class ToleranceCheck:
    """`outcome`: "met", "not-met" or "not-applicable" (with `reason`). `achieved` is the outward value compared."""
    kind: str
    requested: Fraction
    achieved: Optional[Fraction]
    outcome: str
    reason: str = ""


@dataclass(frozen=True)
class AmplitudeBounds:
    """The development amplitude disk and probability interval at one site (development calculation).

    center = V(1, x) exactly, radius R (radius_gram or radius_l1). |center| is bounded outward by rationals
    abs_lower <= |center| <= abs_upper (exact, and equal, when |center|^2 is the square of a rational; otherwise
    floor and ceiling of sqrt(|center|^2) at `sqrt_digits` decimal places, by integer square roots). Then
    amplitude_lower = max(0, abs_lower - R), amplitude_upper = abs_upper + R, and, only when ||f||^2 = 1 (so that
    |u(t, x)|^2 is a probability), probability_lower = amplitude_lower^2, probability_upper =
    min(1, amplitude_upper)^2. These enclose [max(0, |c| - R)^2, min(1, |c| + R)^2] from outside. They would bound
    |u(t, x)| and |u(t, x)|^2 if ||u(t) - V(1)|| <= R, which is the unproved RES-G reading of the radius."""
    site: tuple[int, ...]
    center: Gauss
    center_abs_sq: Fraction
    abs_lower: Fraction
    abs_upper: Fraction
    abs_exact: bool
    sqrt_digits: int
    radius_kind: str
    radius: Fraction
    amplitude_lower: Fraction
    amplitude_upper: Fraction
    datum_norm_sq: Fraction
    probability_lower: Optional[Fraction]
    probability_upper: Optional[Fraction]
    probability_note: str
    status: str = STATUS_DEVELOPMENT


@dataclass(frozen=True)
class TrajectoryResult:
    """What `evaluate_trajectory` returns. Orthogonal fields:
    - `input_validity`: "valid", "invalid" (one of the evaluator's five input classes, in `input_error`) or "over-cap"
      (`resource-limit`: says nothing about the input's correctness);
    - `calculation`: "development-calculation" when the evaluator evaluated, else "not-evaluated";
    - `quantities`: the exact numbers (None unless evaluated);
    - `amplitude`: the development amplitude disk at the queried site (None without a query or a calculation);
    - `tolerance`: the tolerance check (None without a tolerance).
    No field is a verdict; `basis` says what the radius rests on."""
    request_bytes: bytes
    input_validity: str
    input_error: Optional[str]
    input_reason: str
    calculation: str
    evaluator_exit_code: int
    evaluator_output: bytes
    quantities: Optional[DevelopmentQuantities]
    amplitude: Optional[AmplitudeBounds]
    tolerance: Optional[ToleranceCheck]
    basis: str = BASIS


def _digits_int(s: str) -> int:
    """int(s) for a decimal digit string of any length, under any interpreter limit on str-to-int conversion."""
    if len(s) <= 2000:
        return int(s)
    half = len(s) // 2
    return _digits_int(s[:-half]) * 10 ** half + _digits_int(s[-half:])


def _rational(s) -> Fraction:
    if type(s) is not str:
        raise RuntimeError("evaluator output: a rational is not a string")
    n, slash, m = s.partition("/")
    return Fraction(_digits_int(n), _digits_int(m) if slash else 1)


def _quantities(line: bytes) -> DevelopmentQuantities:
    o = json.loads(line)
    if o.get("format") != _R.OUTPUT_FORMAT or o.get("development_only") is not True:
        raise RuntimeError("evaluator output: not an oscint-residual-output/0 line")
    rat = _rational
    rats = lambda k: tuple(rat(x) for x in o[k])  # noqa: E731
    return DevelopmentQuantities(
        d=o["d"], degree=o["degree"], digits=o["digits"], residual_sites=o["residual_sites"],
        exterior_sites=o["exterior_sites"], e0sq=rat(o["e0sq"]), residual_sq=rats("residual_sq"), E=rat(o["E"]),
        bernstein_sq=rats("bernstein_sq"), B2=rat(o["B2"]), up_e0=rat(o["up_e0"]), up_E=rat(o["up_E"]),
        up_bernstein=rats("up_bernstein"), radius_gram=rat(o["radius_gram"]), radius_l1=rat(o["radius_l1"]))


def _sqrt_square(q: Fraction) -> Optional[Fraction]:
    """sqrt(q) if q >= 0 is the square of a rational, else None (q in lowest terms: both parts must be squares)."""
    a, b = isqrt(q.numerator), isqrt(q.denominator)
    return Fraction(a, b) if a * a == q.numerator and b * b == q.denominator else None


def _sqrt_down(q: Fraction, digits: int) -> Fraction:
    """floor(sqrt(q) * 10^digits) / 10^digits, by integer square roots: its square is at most q."""
    scaled = q * 10 ** (2 * digits)
    return Fraction(isqrt(scaled.numerator // scaled.denominator), 10 ** digits)


def _amplitude(req: TrajectoryRequest, q: DevelopmentQuantities, site, radius_kind: str,
               sqrt_digits: int) -> AmplitudeBounds:
    x = _site(site, req.d, "site")
    c = req.center(x)
    abs_sq = c[0] * c[0] + c[1] * c[1]
    exact = _sqrt_square(abs_sq)
    if exact is not None:
        lo = hi = exact
    else:
        lo, hi = _sqrt_down(abs_sq, sqrt_digits), _R.up(abs_sq, sqrt_digits)  # up: the evaluator's ceiling sqrt
    r = q.radius_gram if radius_kind == "gram" else q.radius_l1
    a_lo, a_hi = max(_ZERO, lo - r), hi + r
    norm_sq = req.datum_norm_sq()
    if norm_sq == 1:
        p_lo, p_hi = a_lo * a_lo, min(Fraction(1), a_hi) ** 2
        note = "||f||^2 = 1: |u(t, x)|^2 is a probability; the upper end is capped at 1 by unitarity"
    else:
        p_lo = p_hi = None
        note = f"no probability interval: ||f||^2 = {_format(norm_sq)}, not 1"
    return AmplitudeBounds(x, c, abs_sq, lo, hi, exact is not None, sqrt_digits, radius_kind, r, a_lo, a_hi,
                           norm_sq, p_lo, p_hi, note)


def _tolerance(tol: Tolerance, q: Optional[DevelopmentQuantities], amp: Optional[AmplitudeBounds],
               radius_kind: str) -> ToleranceCheck:
    if q is None:
        return ToleranceCheck(tol.kind, tol.value, None, "not-applicable", "the evaluator did not evaluate")
    if tol.kind == "amplitude-radius":
        achieved = q.radius_gram if radius_kind == "gram" else q.radius_l1
    else:
        if amp is None:
            return ToleranceCheck(tol.kind, tol.value, None, "not-applicable", "no site was queried")
        if amp.probability_lower is None or amp.probability_upper is None:
            return ToleranceCheck(tol.kind, tol.value, None, "not-applicable", amp.probability_note)
        achieved = amp.probability_upper - amp.probability_lower
    return ToleranceCheck(tol.kind, tol.value, achieved, "met" if achieved <= tol.value else "not-met")


def evaluate_trajectory(request: TrajectoryRequest, *, site=None, radius: str = "gram",
                        tolerance: Optional[Tolerance] = None,
                        sqrt_digits: int = DEFAULT_SQRT_DIGITS) -> TrajectoryResult:
    """Run the frozen evaluator (`oscint_cert.residual.evaluate`) in process on `request.to_bytes()` and wrap its
    outcome. With `site`, the development amplitude disk and probability interval there, with the radius `radius`
    ("gram": radius_gram, "l1": radius_l1). With `tolerance`, a check reported in its own field. An internal failure
    of the evaluator propagates as an exception (never a result)."""
    if type(request) is not TrajectoryRequest:
        raise TrajectoryInputError("request must be a TrajectoryRequest (use build_request)")
    if radius not in RADIUS_KINDS:
        raise TrajectoryInputError(f"radius must be one of {RADIUS_KINDS}, not {radius!r}")
    if tolerance is not None and type(tolerance) is not Tolerance:
        raise TrajectoryInputError("tolerance must be None or a Tolerance")
    if type(sqrt_digits) is not int or not 0 <= sqrt_digits <= MAX_SQRT_DIGITS:
        raise TrajectoryInputError(f"sqrt_digits: a built-in int between 0 and {MAX_SQRT_DIGITS} is required")
    if site is not None:
        _site(site, request.d, "site")  # refused before the evaluator runs
    raw = request.to_bytes()
    outcome = _R.evaluate(raw)
    if outcome.error is not None:
        validity = "over-cap" if outcome.error == "resource-limit" else "invalid"
        q = amp = None
        calculation = STATUS_NOT_EVALUATED
    else:
        validity = "valid"
        q = _quantities(outcome.stdout)
        amp = None if site is None else _amplitude(request, q, site, radius, sqrt_digits)
        calculation = STATUS_DEVELOPMENT
    check = None if tolerance is None else _tolerance(tolerance, q, amp, radius)
    return TrajectoryResult(raw, validity, outcome.error, outcome.reason, calculation, outcome.exit_code,
                            outcome.stdout, q, amp, check)
