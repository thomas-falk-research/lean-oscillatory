# SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>
#
# SPDX-License-Identifier: Apache-2.0
"""Exact model types for the workflow facade (EXPERIMENTAL; packet ADOPT, milestone M1, first slice; additive).

Not part of the checker and not exported from `oscint_cert`: import it as `oscint_cert.model`. Nothing here produces
or checks a certificate; these types only describe, exactly and immutably, what a caller asks the producer for. Every
type is a frozen dataclass whose collections are tuples, and whose constructor validates every field (direct
construction, `dataclasses.replace` and the factories all run the same checks). A refused input raises `ModelError`
(a `ValueError`) or one of its subclasses, before anything reaches the producer; it is never a verdict.

- `ExactRational`: an exact rational in canonical form (denominator positive, numerator and denominator coprime). Made
  from an ASCII numeral of the certificate contract (`"7/2"`, `"-0.25"`, `"3"`; no sign on the denominator, no `+`,
  no exponent, no spaces), from a built-in `int` (never a `bool`), or explicitly from a `fractions.Fraction`. A
  `float`, a `bool`, a `decimal.Decimal` and every other type are refused (`InexactNumberError`): there is no
  conversion from an approximate number. Three caps, checked in this order: (1) a numeral given as text of more than
  `MAX_TEXT` (100) characters is refused before it is scanned or any integer is built; (2) a numerator or
  denominator of more than `MAX_DIGITS` (100) decimal digits is refused by comparison, before it is converted to text
  (for an `int` or a `Fraction` the integers exist already: they are the caller's); (3) at construction, a value
  whose canonical numeral (`text`) has more than `MAX_TEXT` characters is refused, since that is the contract's
  input budget (contract 0.2, section 4: an input numeral longer than 100 characters is beyond the computation
  budget) and the producer would refuse it. A numeral the contract accepts can therefore be refused here when its
  canonical form is longer ("0." and 98 digits becomes a fraction of 198 characters): write it in canonical form.
- `Site`: exactly `d` signed integers, 1 <= d <= 4, each of modulus at most 10^6 (the producer's supported range).
- `InfiniteStencil`: the hopping `h` of `u' = iHu`, `(Hg)(x) = sum_z h(z) g(x - z)`, on the infinite lattice Z^d,
  as entries (offset, re, im) with unique offsets. Hermitian, checked on every entry, including those whose
  coefficient is 0, before anything else uses the stencil: every opposite offset is present with the conjugate
  coefficient (an entry at offset 0 has im = 0). A missing opposite is refused, never completed; no entry is ever
  pruned (an entry with coefficient 0 changes the reachable set R_N(y) of statement HOP-E and hence the envelope).
- The sign convention is explicit: a stencil made by `InfiniteStencil.of`, by the constructor or by
  `dataclasses.replace` is taken as given (`sign` "checker"); a physical Hamiltonian of `i psi' = H_phys psi` enters
  only through `from_physical_hamiltonian`, which negates every coefficient (h = -h_phys) and records `sign`
  "negated-physical". `sign` is not an argument of any public constructor: only `from_physical_hamiltonian` sets
  "negated-physical" (through a module-private token), so the label cannot be put on coefficients that were not
  converted. `to_physical_hamiltonian` is the inverse conversion. No other function changes a sign.
- `Boundary`: `Infinite()`, `Periodic(periods)` and `OpenBox(lo, hi)` are distinct variants; nothing converts one
  into another. `domain_of` maps `Infinite()` to the contract's `{"type": "infinite"}` and refuses the other two with
  `UnsupportedBoundary`: no certificate kind covers a finite or periodic domain (contract 0.2, section 8).

Trust boundary (as for `oscint_cert.api`): these are in-memory objects of a trusted application. Python has no
access control; `object.__setattr__` and similar in-process tampering bypass every check here, and nothing in this
module claims otherwise. Only the checker (`oscint_cert.api.verify_bytes`) reports a status.
"""
from __future__ import annotations

from collections.abc import Mapping
from dataclasses import InitVar, dataclass, field
from fractions import Fraction
from math import gcd

from . import cert as _C
from . import hop as _H
from . import rational as _R

__all__ = ["ModelError", "InexactNumberError", "UnsupportedBoundary", "ExactRational", "Site", "Hop",
           "InfiniteStencil", "Boundary", "Infinite", "Periodic", "OpenBox", "domain_of", "lattice_laplacian",
           "from_physical_hamiltonian", "to_physical_hamiltonian", "SIGN_CHECKER", "SIGN_NEGATED_PHYSICAL",
           "MAX_TEXT", "MAX_DIGITS", "MAX_D", "MAX_SITE", "MAX_OFFSET", "MAX_HOPS"]

MAX_TEXT = _C.INPUT_LEN       # characters of a numeral given as text (the checker's input-numeral budget, 100)
MAX_DIGITS = 100              # |numerator| and denominator below 10^MAX_DIGITS: at most 100 digits each
_BOUND = 10 ** MAX_DIGITS
MAX_D = _H.MAX_D              # 4: the dimensions of hop-entry (contract 0.2, section 8)
MAX_SITE = _H.MAX_SITE        # 10^6: a coordinate of a site
MAX_OFFSET = _H.MAX_OFFSET    # 1000: a coordinate of an offset
MAX_HOPS = _H.MAX_HOPS        # 64 entries

SIGN_CHECKER = "checker"                  # h as given: u' = iHu (the contract's convention)
SIGN_NEGATED_PHYSICAL = "negated-physical"  # h = -h_phys, from i psi' = H_phys psi, by from_physical_hamiltonian
_SIGNS = (SIGN_CHECKER, SIGN_NEGATED_PHYSICAL)
_NEGATED = object()  # module-private: the token by which only from_physical_hamiltonian records SIGN_NEGATED_PHYSICAL


class ModelError(ValueError):
    """An input the model refuses. Raised before the producer: no certificate, no verdict."""


class InexactNumberError(ModelError, TypeError):
    """A number that is not exact by type (a float, a bool, a Decimal, ...): write rationals as strings such as
    "7/2" or "0.25", integers as int, or pass a fractions.Fraction explicitly."""


class UnsupportedBoundary(ModelError):
    """A boundary that no certificate kind covers (a periodic or open box), refused before the producer."""


def _is_int(v):
    return type(v) is int  # not bool, not an int subclass (IntEnum, numpy integers are other types)


def _within(n):
    return -_BOUND < n < _BOUND  # a comparison: no conversion to text, whatever the size of n


@dataclass(frozen=True)
class ExactRational:
    """An exact rational numerator/denominator in canonical form. Construct it with `ExactRational.of(value)`."""
    numerator: int
    denominator: int = 1

    def __post_init__(self):
        n, d = self.numerator, self.denominator
        if not _is_int(n) or not _is_int(d):
            raise InexactNumberError("ExactRational: numerator and denominator must be built-in int (not bool)")
        if not (_within(n) and _within(d)):
            raise ModelError(f"ExactRational: numerator and denominator must have at most {MAX_DIGITS} digits (cap)")
        if d <= 0:
            raise ModelError("ExactRational: the denominator must be positive")
        if gcd(n, d) != 1:
            raise ModelError("ExactRational: not in canonical form (numerator and denominator have a common factor); "
                             "use ExactRational.of")
        if len(self.text) > MAX_TEXT:  # the integers are below 10^100: their text is cheap to build
            raise ModelError(f"ExactRational: the canonical numeral has {len(self.text)} characters, more than "
                             f"{MAX_TEXT}, the contract's input budget (the producer would refuse it as beyond the "
                             "computation budget)")

    @classmethod
    def of(cls, value) -> ExactRational:
        """From an ASCII numeral (str), a built-in int, a fractions.Fraction, or an ExactRational (returned as is).
        Anything else, a float or a bool in particular, raises InexactNumberError."""
        if type(value) is ExactRational:
            return value
        if type(value) is str:
            return cls.parse(value)
        if _is_int(value):
            if not _within(value):
                raise ModelError(f"an integer of more than {MAX_DIGITS} digits is beyond the model's cap")
            return cls(value, 1)
        if isinstance(value, Fraction):
            return cls.from_fraction(value)
        raise InexactNumberError(f"not an exact number: {type(value).__name__} (write rationals as strings such as "
                                 f"\"7/2\" or \"0.25\", integers as int, or pass a fractions.Fraction)")

    @classmethod
    def parse(cls, text: str) -> ExactRational:
        """From a numeral of the certificate contract: -?D+, -?D+/D+ (nonzero denominator) or -?D+.D+, ASCII digits.
        The length cap is checked first, then the grammar, and only then are integers built."""
        if type(text) is not str:
            raise InexactNumberError(f"a numeral must be a str, not {type(text).__name__}")
        if len(text) > MAX_TEXT:
            raise ModelError(f"a numeral of {len(text)} characters exceeds the cap of {MAX_TEXT} (nothing converted)")
        err = _R.numeral_error(text)
        if err is not None:
            raise ModelError(f"not an exact rational numeral: {err}")
        return cls.from_fraction(_R.parse_rational(text))

    @classmethod
    def from_fraction(cls, value: Fraction) -> ExactRational:
        """From a fractions.Fraction, explicitly. A Fraction holds exactly what it was made from: one made from a
        float holds that float's binary value, which is the caller's choice and is not detected here."""
        if not isinstance(value, Fraction):
            raise InexactNumberError(f"not a Fraction: {type(value).__name__}")
        n, d = value.numerator, value.denominator
        if not (_is_int(n) and _is_int(d)):
            raise InexactNumberError("a Fraction whose numerator or denominator is not a built-in int")
        if not (_within(n) and _within(d)):
            raise ModelError(f"a Fraction with more than {MAX_DIGITS} digits is beyond the model's cap")
        return cls(n, d)  # Fraction is normalised: d > 0, gcd 1 (checked again by __post_init__)

    @property
    def text(self) -> str:
        """The canonical numeral: "n" for an integer, else "n/d"."""
        n = _R.int_to_digits(self.numerator)
        return n if self.denominator == 1 else f"{n}/{_R.int_to_digits(self.denominator)}"

    def to_fraction(self) -> Fraction:
        return Fraction(self.numerator, self.denominator)

    def __neg__(self) -> ExactRational:
        return ExactRational(-self.numerator, self.denominator)

    def __str__(self) -> str:
        return self.text


def _snapshot_sequence(v, what):
    """A list or tuple as a tuple, taken once; any other container (a generator, a str, a mapping) is refused."""
    if type(v) not in (list, tuple):
        raise ModelError(f"{what}: a list or tuple is required, not {type(v).__name__}")
    return tuple(v)


def _coords(v, what, d, cap):
    if type(v) is not tuple:
        raise ModelError(f"{what}: a tuple of integers is required, not {type(v).__name__}")
    if d is not None and len(v) != d:
        raise ModelError(f"{what}: exactly d = {d} coordinates are required, not {len(v)}")
    for i, c in enumerate(v):
        if not _is_int(c):
            raise InexactNumberError(f"{what}[{i}]: a built-in int is required, not {type(c).__name__}")
        if abs(c) > cap:
            raise ModelError(f"{what}[{i}]: modulus above {cap} (beyond the producer's supported range)")
    return v


def _dimension(d):
    if not _is_int(d):
        raise ModelError(f"d: a built-in int is required, not {type(d).__name__}")
    if not 1 <= d <= MAX_D:
        raise ModelError(f"d = {d}: the model supports 1 <= d <= {MAX_D}")
    return d


@dataclass(frozen=True)
class Site:
    """A lattice site: exactly d signed integers (1 <= d <= 4), each of modulus at most 10^6."""
    coords: tuple[int, ...]

    def __post_init__(self):
        if type(self.coords) is not tuple:
            raise ModelError(f"Site: a tuple of integers is required, not {type(self.coords).__name__}")
        _dimension(len(self.coords))
        _coords(self.coords, "site", None, MAX_SITE)

    @classmethod
    def of(cls, coords, d: int | None = None) -> Site:
        """From a list or tuple of ints (snapshotted once); with `d`, exactly d of them."""
        if type(coords) is Site:
            c = coords.coords
        else:
            c = _snapshot_sequence(coords, "site")
        s = cls(c)
        if d is not None and s.d != _dimension(d):
            raise ModelError(f"site: exactly d = {d} coordinates are required, not {s.d}")
        return s

    @property
    def d(self) -> int:
        return len(self.coords)


@dataclass(frozen=True)
class Hop:
    """One entry of a stencil: the offset z and the coefficient h(z) = re + i im."""
    offset: tuple[int, ...]
    re: ExactRational
    im: ExactRational

    def __post_init__(self):
        _coords(self.offset, "offset", None, MAX_OFFSET)
        if type(self.re) is not ExactRational or type(self.im) is not ExactRational:
            raise ModelError("Hop: re and im must be ExactRational (use InfiniteStencil.of to convert)")

    @property
    def is_zero(self) -> bool:
        return self.re.numerator == 0 and self.im.numerator == 0


def _entry(e, i, d):
    """One entry of `InfiniteStencil.of`: a (z, re, im) triple or a mapping with exactly z, re, im (each value read
    once)."""
    if isinstance(e, Mapping):
        keys = set(e.keys())
        if keys != {"z", "re", "im"}:
            raise ModelError(f"entry {i}: a mapping must have exactly the keys z, re, im")
        z, re, im = e["z"], e["re"], e["im"]
    elif type(e) in (list, tuple):
        if len(e) != 3:
            raise ModelError(f"entry {i}: a triple (z, re, im) is required")
        z, re, im = e
    else:
        raise ModelError(f"entry {i}: a (z, re, im) triple or a mapping is required, not {type(e).__name__}")
    z = _coords(_snapshot_sequence(z, f"entry {i} offset"), f"entry {i} offset", d, MAX_OFFSET)
    return Hop(z, ExactRational.of(re), ExactRational.of(im))


@dataclass(frozen=True)
class InfiniteStencil:
    """A Hermitian finite-range hopping on the infinite lattice Z^d, in the contract's convention u' = iHu (see the
    module docstring). `sign` records how the coefficients were obtained: "negated-physical" only for a stencil made
    by `from_physical_hamiltonian`; "checker" (as given) for every other, including one made by
    `dataclasses.replace`. `sign` is not a constructor argument: `InfiniteStencil(d, hops)` only."""
    d: int
    hops: tuple[Hop, ...]
    sign: str = field(init=False)
    _origin: InitVar[object] = None

    def __post_init__(self, _origin):
        if _origin is None:
            object.__setattr__(self, "sign", SIGN_CHECKER)
        elif _origin is _NEGATED:
            object.__setattr__(self, "sign", SIGN_NEGATED_PHYSICAL)
        else:
            raise ModelError("InfiniteStencil: the sign label is not an argument (InfiniteStencil(d, hops) takes the "
                             "coefficients as given; a physical Hamiltonian enters through from_physical_hamiltonian)")
        d = _dimension(self.d)
        if type(self.hops) is not tuple:
            raise ModelError(f"InfiniteStencil: hops must be a tuple of Hop, not {type(self.hops).__name__}")
        if len(self.hops) > MAX_HOPS:
            raise ModelError(f"InfiniteStencil: more than {MAX_HOPS} entries")
        table = {}
        for i, h in enumerate(self.hops):  # every entry, also those with coefficient 0: nothing is pruned
            if type(h) is not Hop:
                raise ModelError(f"InfiniteStencil: entry {i} is not a Hop")
            if len(h.offset) != d:
                raise ModelError(f"entry {i}: offset of length {len(h.offset)}, not d = {d}")
            if h.offset in table:
                raise ModelError(f"entry {i}: the offset {list(h.offset)} appears twice")
            table[h.offset] = (h.re, h.im)
        for z, (re, im) in table.items():  # Hermitian: h(-z) = conj h(z); at z = 0 this is im = 0
            mz = tuple(-c for c in z)
            if mz not in table:
                raise ModelError(f"not Hermitian: no entry with the offset {list(mz)}, the opposite of {list(z)} "
                                 "(a missing opposite is never completed; give it, with coefficient 0 if need be)")
            re2, im2 = table[mz]
            if re2 != re or im2 != -im:
                raise ModelError(f"not Hermitian: h({list(mz)}) is not the conjugate of h({list(z)})")

    @classmethod
    def of(cls, d: int, entries) -> InfiniteStencil:
        """From `d` and a list or tuple of entries, each a (z, re, im) triple or a mapping with exactly the keys z,
        re, im; coefficients as for `ExactRational.of`. The list is snapshotted once; `sign` is "checker": the
        coefficients are h of u' = iHu exactly as given."""
        d = _dimension(d)
        items = _snapshot_sequence(entries, "entries")
        if len(items) > MAX_HOPS:
            raise ModelError(f"InfiniteStencil: more than {MAX_HOPS} entries")
        return cls(d, tuple(_entry(e, i, d) for i, e in enumerate(items)))

    def m_prime(self) -> Fraction:
        """M' = sum over the entries of |re| + |im| (contract 0.2, section 8)."""
        return sum((abs(h.re.to_fraction()) + abs(h.im.to_fraction()) for h in self.hops), Fraction(0))

    def operator(self) -> dict:
        """{offset: (re, im)} over the entries whose coefficient is not 0 (the operator H; the stencil itself keeps
        every entry)."""
        return {h.offset: (h.re, h.im) for h in self.hops if not h.is_zero}

    def is_lattice_laplacian(self) -> bool:
        """True iff H is the lattice Laplacian of statement LS-D, (Delta g)(x) = sum_j (g(x + e_j) + g(x - e_j) -
        2 g(x)): h(+-e_j) = 1, h(0) = -2d, every other coefficient 0 (entries with coefficient 0 are allowed), in the
        checker's convention u' = iHu."""
        return self.operator() == _laplacian_operator(self.d)

    def to_json(self) -> dict:
        return {"d": self.d, "sign": self.sign,
                "hops": [{"z": list(h.offset), "re": h.re.text, "im": h.im.text} for h in self.hops]}


def _unit(d, j, s):
    return tuple(s if k == j else 0 for k in range(d))


def _laplacian_operator(d):
    one, zero = ExactRational(1), ExactRational(0)
    op = {_unit(d, j, s): (one, zero) for j in range(d) for s in (1, -1)}
    op[(0,) * d] = (ExactRational(-2 * d), zero)
    return op


def lattice_laplacian(d: int) -> InfiniteStencil:
    """The stencil of the lattice Laplacian of statement LS-D in the checker's convention (u' = i Delta u):
    h(+-e_j) = 1 for j < d and h(0) = -2d. A physical Hamiltonian H_phys = -Delta gives the same stencil through
    `from_physical_hamiltonian`."""
    d = _dimension(d)
    return InfiniteStencil(d, tuple(Hop(z, re, im) for z, (re, im) in _laplacian_operator(d).items()))


def from_physical_hamiltonian(d: int, entries) -> InfiniteStencil:
    """The explicit sign conversion: for `i psi' = H_phys psi` with `(H_phys g)(x) = sum_z h_phys(z) g(x - z)`,
    given as entries of h_phys (as for `InfiniteStencil.of`), the stencil h = -h_phys of `u' = iHu` (every
    coefficient negated, `sign` "negated-physical"). The time is unchanged and is in the units of the coefficients
    (assumption `sign-convention` of the kind hop-entry). The Hermitian check applies to h_phys as given. A negated
    coefficient whose canonical numeral would exceed `MAX_TEXT` characters (a positive one of exactly 100) is
    refused (ModelError)."""
    phys = InfiniteStencil.of(d, entries)
    return InfiniteStencil(phys.d, tuple(Hop(h.offset, -h.re, -h.im) for h in phys.hops), _NEGATED)


def to_physical_hamiltonian(stencil: InfiniteStencil) -> tuple[Hop, ...]:
    """The inverse of the conversion: the entries of h_phys = -h, in the stencil's order (for any stencil, whatever
    its `sign` label: the label records provenance, the coefficients are always h of u' = iHu)."""
    if type(stencil) is not InfiniteStencil:
        raise ModelError("an InfiniteStencil is required")
    return tuple(Hop(h.offset, -h.re, -h.im) for h in stencil.hops)


@dataclass(frozen=True)
class Boundary:
    """The domain of the lattice. Only its variants `Infinite`, `Periodic` and `OpenBox` can be made."""

    def __post_init__(self):
        if type(self) not in (Infinite, Periodic, OpenBox):
            raise TypeError("Boundary is abstract: use Infinite(), Periodic(periods) or OpenBox(lo, hi)")


@dataclass(frozen=True)
class Infinite(Boundary):
    """The infinite lattice Z^d: the only domain any certificate kind covers."""


@dataclass(frozen=True)
class Periodic(Boundary):
    """The torus Z^d / (periods), each period a positive int. Representable, refused by `domain_of`."""
    periods: tuple[int, ...]

    def __post_init__(self):
        super().__post_init__()
        if type(self.periods) is not tuple:
            raise ModelError("Periodic: periods must be a tuple of int")
        _dimension(len(self.periods))
        for p in _coords(self.periods, "period", None, MAX_SITE):
            if p < 1:
                raise ModelError("Periodic: every period must be a positive int")


@dataclass(frozen=True)
class OpenBox(Boundary):
    """The box lo <= x <= hi (coordinatewise) with an open boundary. Representable, refused by `domain_of`."""
    lo: tuple[int, ...]
    hi: tuple[int, ...]

    def __post_init__(self):
        super().__post_init__()
        if type(self.lo) is not tuple or type(self.hi) is not tuple:
            raise ModelError("OpenBox: lo and hi must be tuples of int")
        _dimension(len(self.lo))
        _coords(self.lo, "lo", None, MAX_SITE)
        _coords(self.hi, "hi", len(self.lo), MAX_SITE)
        if any(a > b for a, b in zip(self.lo, self.hi)):
            raise ModelError("OpenBox: lo must not exceed hi in any coordinate")


def domain_of(boundary: Boundary) -> dict:
    """The contract's `domain` input for `boundary`: {"type": "infinite"} for Infinite(); UnsupportedBoundary for
    Periodic and OpenBox (no kind covers them; contract 0.2, section 8: "open and periodic boxes are not defined in
    this revision"); ModelError for anything else. Never a conversion between variants."""
    t = type(boundary)
    if t is Infinite:
        return {"type": "infinite"}
    if t in (Periodic, OpenBox):
        raise UnsupportedBoundary(f"{t.__name__}: no certificate kind covers this domain (contract 0.2, section 8: "
                                  "open and periodic boxes are not defined); refused before the producer, and never "
                                  "replaced by the infinite lattice")
    raise ModelError(f"not a Boundary variant: {t.__name__}")
