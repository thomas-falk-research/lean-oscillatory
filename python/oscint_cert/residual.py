# SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>
#
# SPDX-License-Identifier: Apache-2.0
"""The residual evaluator, specification version 0: a development backend (development only).

Specification: docs/dev/residual-evaluator-spec.md; frozen fixtures: docs/dev/residual-fixtures-v0.

A calculator. For a Hermitian finite-range hopping on Z^d with Gaussian-rational coefficients, a rational time, a
finitely supported datum and a polynomial-in-time candidate it computes the exact residual of the candidate in
u' = iHu and a few exact rational numbers derived from it. It issues no verdict, no certificate and no status, it
is not part of the certificate contract, it registers no certificate kind, and no number it prints is a proved or a
certified bound. Its exit codes mean only: 0 evaluated, 1 input error, 2 over a cap, 3 transport or usage,
4 internal.

Self-contained on purpose: the JSON reader, the numeral reader and the integer formatting are written here from the
specification and share no code with the certificate checker (`oscint_cert.cert`, `oscint_cert.rational`), whose
lexical limits and outcomes are those of another document. Standard library only; exact arithmetic on integers and
`fractions.Fraction`; no floating point anywhere.

    python3 -m oscint_cert.residual [PATH]
"""
from __future__ import annotations

import re
import sys
from dataclasses import dataclass
from fractions import Fraction
from math import comb, isqrt
from typing import BinaryIO, Optional, Sequence

INPUT_FORMAT = "oscint-residual-input/0"
OUTPUT_FORMAT = "oscint-residual-output/0"
ERROR_FORMAT = "oscint-residual-error/0"

# section 4: the caps (a value exactly at a cap is accepted)
MAX_BYTES = 1048576
MAX_D = 4
MAX_DIGITS = 60
MAX_HOPS = 64
MAX_DEGREE = 64
MAX_DATUM_ENTRIES = 2048
MAX_CANDIDATE_ENTRIES = 2048
MAX_SITE_BOUND = 32768
MAX_SITE_COORDINATE = 1000000
MAX_OFFSET_COORDINATE = 1000
MAX_NUMERAL_CHARS = 200
MAX_WRITTEN_BITS = 256

# section 2.1: syntax limits (not caps)
MAX_JSON_INT_DIGITS = 300
MAX_DEPTH = 32

# section 3: the six classes that have an error line, with their exit codes
EXIT_CODES = {
    "input-syntax": 1,
    "input-schema": 1,
    "input-range": 1,
    "input-duplicate": 1,
    "input-not-hermitian": 1,
    "resource-limit": 2,
}
EXIT_TRANSPORT_OR_USAGE = 3
EXIT_INTERNAL = 4

USAGE = (
    "usage: python3 -m oscint_cert.residual [PATH]\n"
    "\n"
    "The residual evaluator, specification version 0 (docs/dev/residual-evaluator-spec.md).\n"
    "This is a development only backend: a calculator. It issues no verdict and no certificate,\n"
    "and no number it prints is a proved or a certified bound.\n"
    "\n"
    "PATH is the input file; without it, or with -, the input is standard input.\n"
    "Exit codes: 0 evaluated, 1 input error, 2 over a cap, 3 transport or usage, 4 internal.\n"
)

Site = tuple[int, ...]
Gauss = tuple[Fraction, Fraction]


class InputError(Exception):
    """One of the six input classes of section 3; `reason` is free-form text for standard error."""

    def __init__(self, error_class: str, reason: str) -> None:
        super().__init__(reason)
        self.error_class = error_class
        self.reason = reason


@dataclass(frozen=True)
class Outcome:
    """What the library entry point returns: the exit code, the error class (None when evaluated), the exact bytes
    for standard output (the output line or the error line) and a free-form reason for standard error."""
    exit_code: int
    error: Optional[str]
    stdout: bytes
    reason: str = ""


# ---------------------------------------------------------------------------------------------------------------
# section 2.1: the JSON subset
# ---------------------------------------------------------------------------------------------------------------

_WS = re.compile(r"[ \t\n\r]*")
_INT = re.compile(r"-?(?:0|[1-9][0-9]*)")
_PLAIN = re.compile(r'[^"\\\x00-\x1f]*')
_HEX4 = re.compile(r"[0-9a-fA-F]{4}")
_ESCAPES = {'"': '"', "\\": "\\", "/": "/", "b": "\b", "f": "\f", "n": "\n", "r": "\r", "t": "\t"}
_LITERALS = (("true", True), ("false", False), ("null", None))


def _syntax(reason: str, pos: int) -> InputError:
    return InputError("input-syntax", f"{reason} (at character {pos})")


def _parse_string(text: str, pos: int) -> tuple[str, int]:
    """text[pos] is the opening quote; returns the decoded string and the position after the closing quote."""
    pos += 1
    parts: list[str] = []
    n = len(text)
    while True:
        m = _PLAIN.match(text, pos)
        end = m.end() if m is not None else pos
        if end > pos:
            parts.append(text[pos:end])
            pos = end
        if pos >= n:
            raise _syntax("unterminated string", pos)
        ch = text[pos]
        if ch == '"':
            return "".join(parts), pos + 1
        if ch != "\\":
            raise _syntax("unescaped control character in a string", pos)
        if pos + 1 >= n:
            raise _syntax("unterminated escape", pos)
        esc = text[pos + 1]
        if esc in _ESCAPES:
            parts.append(_ESCAPES[esc])
            pos += 2
            continue
        if esc != "u":
            raise _syntax("unknown escape", pos)
        h = _HEX4.match(text, pos + 2)
        if h is None:
            raise _syntax("malformed \\u escape", pos)
        unit = int(h.group(), 16)
        pos += 6
        if 0xDC00 <= unit <= 0xDFFF:
            raise _syntax("lone low surrogate escape", pos - 6)
        if 0xD800 <= unit <= 0xDBFF:
            low = _HEX4.match(text, pos + 2) if text.startswith("\\u", pos) else None
            if low is None or not 0xDC00 <= int(low.group(), 16) <= 0xDFFF:
                raise _syntax("high surrogate escape without a low surrogate escape", pos - 6)
            unit = 0x10000 + ((unit - 0xD800) << 10) + (int(low.group(), 16) - 0xDC00)
            pos += 6
        parts.append(chr(unit))


def _skip(text: str, pos: int) -> int:
    m = _WS.match(text, pos)
    return m.end() if m is not None else pos


def _parse_value(text: str, pos: int, depth: int) -> tuple[object, int]:
    """Parses the value at text[pos] (no leading whitespace). `depth` is the depth this value has if it is an array
    or an object. JSON integers become int, strings str, arrays list, objects dict, the literals True/False/None."""
    if pos >= len(text):
        raise _syntax("a value is missing", pos)
    ch = text[pos]
    if ch == '"':
        return _parse_string(text, pos)
    if ch == "[":
        if depth > MAX_DEPTH:
            raise _syntax(f"nesting deeper than {MAX_DEPTH}", pos)
        items: list[object] = []
        pos = _skip(text, pos + 1)
        if text.startswith("]", pos):
            return items, pos + 1
        while True:
            item, pos = _parse_value(text, pos, depth + 1)
            items.append(item)
            pos = _skip(text, pos)
            if text.startswith(",", pos):
                pos = _skip(text, pos + 1)
            elif text.startswith("]", pos):
                return items, pos + 1
            else:
                raise _syntax("expected ',' or ']'", pos)
    if ch == "{":
        if depth > MAX_DEPTH:
            raise _syntax(f"nesting deeper than {MAX_DEPTH}", pos)
        members: dict[str, object] = {}
        pos = _skip(text, pos + 1)
        if text.startswith("}", pos):
            return members, pos + 1
        while True:
            if not text.startswith('"', pos):
                raise _syntax("expected a key", pos)
            key, pos = _parse_string(text, pos)
            if key in members:
                raise _syntax("an object has two equal keys", pos)
            pos = _skip(text, pos)
            if not text.startswith(":", pos):
                raise _syntax("expected ':'", pos)
            pos = _skip(text, pos + 1)
            members[key], pos = _parse_value(text, pos, depth + 1)
            pos = _skip(text, pos)
            if text.startswith(",", pos):
                pos = _skip(text, pos + 1)
            elif text.startswith("}", pos):
                return members, pos + 1
            else:
                raise _syntax("expected ',' or '}'", pos)
    for word, value in _LITERALS:
        if text.startswith(word, pos):
            return value, pos + len(word)
    m = _INT.match(text, pos)
    if m is None:
        raise _syntax("not a JSON value", pos)
    token = m.group()
    end = m.end()
    if end < len(text) and text[end] in "0123456789.eE+-":
        raise _syntax("a JSON number that is not an integer token -?(0|[1-9][0-9]*)", pos)
    if len(token) - token.startswith("-") > MAX_JSON_INT_DIGITS:
        raise _syntax(f"a JSON integer of more than {MAX_JSON_INT_DIGITS} digits", pos)
    return int(token), end  # at most 300 digits: below every value the interpreter's digit limit can take


def parse_json(raw: bytes) -> object:
    """The JSON value of `raw` under section 2.1, or InputError("input-syntax")."""
    try:
        text = raw.decode("utf-8", errors="strict")
    except UnicodeDecodeError as e:
        raise InputError("input-syntax", f"not valid UTF-8: {e.reason} at byte {e.start}") from None
    pos = _skip(text, 0)
    value, pos = _parse_value(text, pos, 1)
    pos = _skip(text, pos)
    if pos != len(text):
        raise _syntax("something follows the JSON value", pos)
    return value


# ---------------------------------------------------------------------------------------------------------------
# section 2.2: numerals
# ---------------------------------------------------------------------------------------------------------------

_NUMERAL = re.compile(r"-?[0-9]+(?:/[0-9]+|\.[0-9]+)?")


def numeral_well_formed(s: object) -> bool:
    """Purely lexical (no integer is built): a JSON string in one of the three forms, the denominator of a fraction
    with at least one nonzero digit."""
    if type(s) is not str or _NUMERAL.fullmatch(s) is None:
        return False
    _, slash, den = s.partition("/")
    return not slash or den.strip("0") != ""


def numeral_value(s: str) -> Fraction:
    """The value of a well-formed numeral, after the caps of section 4 on the numeral as written (its length first,
    before any conversion; then the bit lengths of the written numerator and denominator)."""
    if len(s) > MAX_NUMERAL_CHARS:
        raise InputError("resource-limit", f"a numeral of {len(s)} characters (cap {MAX_NUMERAL_CHARS})")
    negative = s.startswith("-")
    body = s[1:] if negative else s
    if "/" in body:
        a, _, b = body.partition("/")
        n_w, d_w = int(a), int(b)
    elif "." in body:
        a, _, f = body.partition(".")
        n_w, d_w = int(a + f), 10 ** len(f)
    else:
        n_w, d_w = int(body), 1
    if n_w.bit_length() > MAX_WRITTEN_BITS or d_w.bit_length() > MAX_WRITTEN_BITS:
        raise InputError("resource-limit", f"a written numerator or denominator of more than {MAX_WRITTEN_BITS} bits")
    return Fraction(-n_w if negative else n_w, d_w)


# ---------------------------------------------------------------------------------------------------------------
# section 3: validation, in the order of the table
# ---------------------------------------------------------------------------------------------------------------

_TOP_KEYS = frozenset(("format", "d", "hops", "t", "datum", "candidate", "digits"))
_HOP_KEYS = frozenset(("z", "re", "im"))
_SITE_KEYS = frozenset(("x", "re", "im"))


def _schema(reason: str) -> InputError:
    return InputError("input-schema", reason)


def _is_int(v: object) -> bool:
    return type(v) is int  # a JSON integer; bool is a different type


def _check_entry_shape(entry: object, keys: frozenset[str], tuple_key: str, where: str) -> None:
    if type(entry) is not dict or entry.keys() != keys:
        raise _schema(f"{where}: not an object with exactly the keys {sorted(keys)}")
    coords = entry[tuple_key]
    if type(coords) is not list or not all(_is_int(c) for c in coords):
        raise _schema(f"{where}: {tuple_key} is not an array of JSON integers")
    if not numeral_well_formed(entry["re"]) or not numeral_well_formed(entry["im"]):
        raise _schema(f"{where}: re or im is not a well-formed numeral")


@dataclass
class Problem:
    """A validated input (steps 2 to 8 passed), by values."""
    d: int
    digits: int
    t: Fraction
    hops: dict[Site, Gauss]
    datum: dict[Site, Gauss]
    candidate: list[dict[Site, Gauss]]


def validate(raw: bytes) -> Problem:
    """Steps 2 to 8 of section 3 on the input bytes (the byte cap of step 1 is the caller's, see `evaluate`).
    Raises InputError with the class of the first failing step."""
    # step 2: the JSON subset
    value = parse_json(raw)

    # step 3: shape, without regard to d
    if type(value) is not dict or value.keys() != _TOP_KEYS:
        raise _schema("the top-level value is not an object with exactly the seven keys")
    if value["format"] != INPUT_FORMAT or type(value["format"]) is not str:
        raise _schema(f"format is not the string {INPUT_FORMAT}")
    d, digits, t_text = value["d"], value["digits"], value["t"]
    hops, datum, candidate = value["hops"], value["datum"], value["candidate"]
    if not _is_int(d) or not _is_int(digits):
        raise _schema("d or digits is not a JSON integer")
    if not numeral_well_formed(t_text):
        raise _schema("t is not a well-formed numeral")
    if type(hops) is not list or type(datum) is not list or type(candidate) is not list:
        raise _schema("hops, datum or candidate is not an array")
    for n, entry in enumerate(hops):
        _check_entry_shape(entry, _HOP_KEYS, "z", f"hops[{n}]")
    for n, entry in enumerate(datum):
        _check_entry_shape(entry, _SITE_KEYS, "x", f"datum[{n}]")
    for j, coefficient in enumerate(candidate):
        if type(coefficient) is not list:
            raise _schema(f"candidate[{j}] is not an array")
        for n, entry in enumerate(coefficient):
            _check_entry_shape(entry, _SITE_KEYS, "x", f"candidate[{j}][{n}]")

    # step 4: ranges
    if d < 0 or digits < 0 or len(candidate) == 0:
        raise InputError("input-range", "d < 0, digits < 0 or an empty candidate")

    # step 5: tuple lengths
    if any(len(entry["z"]) != d for entry in hops):
        raise _schema("an offset z does not have d elements")
    if any(len(entry["x"]) != d for entry in datum) or \
            any(len(entry["x"]) != d for coefficient in candidate for entry in coefficient):
        raise _schema("a site x does not have d elements")

    # step 6: the caps, from counts and token texts, before any site table and before any arithmetic on values
    def over(what: str, got: int, cap: int) -> InputError:
        return InputError("resource-limit", f"{what}: {got if got.bit_length() < 64 else 'a huge value'} (cap {cap})")

    if d > MAX_D:
        raise over("d", d, MAX_D)
    if digits > MAX_DIGITS:
        raise over("digits", digits, MAX_DIGITS)
    if len(hops) > MAX_HOPS:
        raise over("number of hop entries", len(hops), MAX_HOPS)
    if len(candidate) - 1 > MAX_DEGREE:
        raise over("degree", len(candidate) - 1, MAX_DEGREE)
    if len(datum) > MAX_DATUM_ENTRIES:
        raise over("number of datum entries", len(datum), MAX_DATUM_ENTRIES)
    candidate_entries = sum(len(coefficient) for coefficient in candidate)
    if candidate_entries > MAX_CANDIDATE_ENTRIES:
        raise over("number of candidate entries", candidate_entries, MAX_CANDIDATE_ENTRIES)
    site_bound = len(datum) + candidate_entries * (len(hops) + 1)
    if site_bound > MAX_SITE_BOUND:
        raise over("site bound W", site_bound, MAX_SITE_BOUND)
    for entry in hops:
        for c in entry["z"]:
            if abs(c) > MAX_OFFSET_COORDINATE:
                raise over("modulus of an offset coordinate", abs(c), MAX_OFFSET_COORDINATE)
    for entries in [datum] + candidate:
        for entry in entries:
            for c in entry["x"]:
                if abs(c) > MAX_SITE_COORDINATE:
                    raise over("modulus of a site coordinate", abs(c), MAX_SITE_COORDINATE)
    t = numeral_value(t_text)

    def table(entries: list[dict[str, object]], tuple_key: str) -> list[tuple[Site, Gauss]]:
        return [(tuple(e[tuple_key]), (numeral_value(e["re"]), numeral_value(e["im"])))  # type: ignore[arg-type]
                for e in entries]

    hop_list = table(hops, "z")
    datum_list = table(datum, "x")
    candidate_lists = [table(coefficient, "x") for coefficient in candidate]

    # step 7: duplicates, by integer tuples
    def unique(pairs: list[tuple[Site, Gauss]], what: str) -> dict[Site, Gauss]:
        out: dict[Site, Gauss] = {}
        for key, val in pairs:
            if key in out:
                raise InputError("input-duplicate", f"{what} {list(key)} is listed twice")
            out[key] = val
        return out

    hop_map = unique(hop_list, "the offset")
    datum_map = unique(datum_list, "the datum site")
    candidate_maps = [unique(pairs, f"in coefficient {j}, the site") for j, pairs in enumerate(candidate_lists)]

    # step 8: Hermitian, by values
    for z, (re_part, im_part) in hop_map.items():
        opposite = hop_map.get(tuple(-c for c in z))
        if opposite is None or opposite[0] != re_part or opposite[1] != -im_part:
            raise InputError("input-not-hermitian", f"the hop at {list(z)} has no conjugate entry opposite")

    return Problem(d=d, digits=digits, t=t, hops=hop_map, datum=datum_map, candidate=candidate_maps)


# ---------------------------------------------------------------------------------------------------------------
# sections 1 and 5: evaluation
# ---------------------------------------------------------------------------------------------------------------

_ZERO = Fraction(0)


def _total(terms: list[Fraction]) -> Fraction:
    """The exact sum, added pairwise in a balanced tree (the same value as a left-to-right sum; cheaper when the
    denominators differ)."""
    if not terms:
        return _ZERO
    while len(terms) > 1:
        paired = [terms[n] + terms[n + 1] for n in range(0, len(terms) - 1, 2)]
        if len(terms) % 2:
            paired.append(terms[-1])
        terms = paired
    return terms[0]


def up(x: Fraction, digits: int) -> Fraction:
    """Section 1, item 6: k/10^digits with k the least integer k >= 0 such that k^2 >= x * 10^(2 digits)."""
    if x < 0:
        raise ValueError("up of a negative number")
    scaled = x * 10 ** (2 * digits)
    m = -((-scaled.numerator) // scaled.denominator)  # the ceiling
    k = 0 if m == 0 else isqrt(m - 1) + 1
    return Fraction(k, 10 ** digits)


@dataclass(frozen=True)
class Quantities:
    """The quantities of section 1 for one input, exactly."""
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


def residual_coefficients(problem: Problem) -> dict[Site, dict[int, Gauss]]:
    """The residual coefficients r_0, ..., r_N by site: {x: {j: r_j(x)}}, nonzero values only, exterior sites
    included. r_j = (j + 1) v_{j+1} - i t H v_j with v_{N+1} = 0."""
    t = problem.t
    scaled_hops = [(z, t * c, t * s) for z, (c, s) in problem.hops.items() if c != 0 or s != 0]
    acc: dict[Site, dict[int, list[Fraction]]] = {}

    def add(x: Site, j: int, re_part: Fraction, im_part: Fraction) -> None:
        cell = acc.setdefault(x, {}).setdefault(j, [_ZERO, _ZERO])
        cell[0] += re_part
        cell[1] += im_part

    for j, coefficient in enumerate(problem.candidate):
        for y, (a, b) in coefficient.items():
            if a == 0 and b == 0:
                continue
            if j >= 1:
                add(y, j - 1, j * a, j * b)  # the term (j' + 1) v_{j'+1} of r_{j'}, j' = j - 1
            for z, tc, ts in scaled_hops:
                # h v = (c + i s)(a + i b) = p + i q;  -i t (p + i q) = t q - i t p
                tp = tc * a - ts * b
                tq = tc * b + ts * a
                add(tuple(yc + zc for yc, zc in zip(y, z)), j, tq, -tp)

    out: dict[Site, dict[int, Gauss]] = {}
    for x, cells in acc.items():
        kept = {j: (cell[0], cell[1]) for j, cell in cells.items() if cell[0] != 0 or cell[1] != 0}
        if kept:
            out[x] = kept
    return out


def quantities(problem: Problem) -> Quantities:
    """Section 1, exactly."""
    n = len(problem.candidate) - 1
    digits = problem.digits

    # item 1
    v0 = problem.candidate[0]
    diff_terms: list[Fraction] = []
    for x in problem.datum.keys() | v0.keys():
        fa, fb = problem.datum.get(x, (_ZERO, _ZERO))
        va, vb = v0.get(x, (_ZERO, _ZERO))
        diff_terms.append((fa - va) ** 2 + (fb - vb) ** 2)
    e0sq = _total(diff_terms)

    residual = residual_coefficients(problem)

    # item 10
    candidate_support = {x for coefficient in problem.candidate for x, (a, b) in coefficient.items()
                         if a != 0 or b != 0}
    residual_sites = len(residual)
    exterior_sites = sum(1 for x in residual if x not in candidate_support)

    # items 2 to 5
    weight = [[Fraction(comb(i, k), comb(n, k)) for k in range(i + 1)] for i in range(n + 1)]
    sq_terms: list[list[Fraction]] = [[] for _ in range(n + 1)]
    gram_terms: list[Fraction] = []
    bernstein_terms: list[list[Fraction]] = [[] for _ in range(n + 1)]
    for cells in residual.values():
        order = sorted(cells)
        site_gram = _ZERO
        for pos, j in enumerate(order):
            a, b = cells[j]
            norm = a * a + b * b
            sq_terms[j].append(norm)
            site_gram += norm / (2 * j + 1)
            for k in order[pos + 1:]:
                c, s = cells[k]
                # Re <r_j, r_k> = Re(conj(a + i b)(c + i s)) = a c + b s
                site_gram += 2 * (a * c + b * s) / (j + k + 1)
        gram_terms.append(site_gram)
        for i in range(order[0], n + 1):
            re_part = _ZERO
            im_part = _ZERO
            for k in order:
                if k > i:
                    break
                a, b = cells[k]
                w = weight[i][k]
                re_part += w * a
                im_part += w * b
            if re_part != 0 or im_part != 0:
                bernstein_terms[i].append(re_part * re_part + im_part * im_part)
    residual_sq = tuple(_total(terms) for terms in sq_terms)
    big_e = _total(gram_terms)
    bernstein_sq = tuple(_total(terms) for terms in bernstein_terms)
    b2 = _total(list(bernstein_sq)) / (n + 1)

    # items 6 to 9
    up_e0 = up(e0sq, digits)
    up_big_e = up(big_e, digits)
    up_bernstein = tuple(up(x, digits) for x in bernstein_sq)
    return Quantities(
        d=problem.d, degree=n, digits=digits, residual_sites=residual_sites, exterior_sites=exterior_sites,
        e0sq=e0sq, residual_sq=residual_sq, E=big_e, bernstein_sq=bernstein_sq, B2=b2,
        up_e0=up_e0, up_E=up_big_e, up_bernstein=up_bernstein,
        radius_gram=up_e0 + up_big_e, radius_l1=up_e0 + _total(list(up_bernstein)) / (n + 1))


# ---------------------------------------------------------------------------------------------------------------
# section 6: output
# ---------------------------------------------------------------------------------------------------------------

_CHUNK_DIGITS = 400  # str() is only ever applied to integers below 10^400: under any interpreter digit limit (>= 640)


def int_to_digits(n: int) -> str:
    """The decimal digits of n >= 0 without leading zeros. Independent of the interpreter's limit on int-to-str
    conversion (sys.set_int_max_str_digits), which this module neither reads nor changes: a long integer is split by
    powers of ten and converted in pieces of at most 400 digits."""
    if n < 0:
        raise ValueError("a negative integer in the output")
    if n.bit_length() <= 1300:  # below 10^392
        return str(n)

    def padded(m: int, width: int) -> str:  # 0 <= m < 10^width
        if width <= _CHUNK_DIGITS:
            return str(m).zfill(width)
        low = width // 2
        q, r = divmod(m, 10 ** low)
        return padded(q, width - low) + padded(r, low)

    width = n.bit_length() * 30103 // 100000 + 2  # log10(2) < 0.30103, so n < 10^width
    return padded(n, width).lstrip("0")


def format_rational(q: Fraction) -> str:
    """The canonical numeral of a nonnegative rational: lowest terms; `p` or `p/q`."""
    if q < 0:
        raise ValueError("a negative rational in the output")
    if q.denominator == 1:
        return int_to_digits(q.numerator)
    return int_to_digits(q.numerator) + "/" + int_to_digits(q.denominator)


def output_line(q: Quantities) -> bytes:
    """The one line of section 6, with its line feed."""
    def rat(x: Fraction) -> str:
        return '"' + format_rational(x) + '"'

    def rats(xs: Sequence[Fraction]) -> str:
        return "[" + ",".join(rat(x) for x in xs) + "]"

    members = [
        ("format", '"' + OUTPUT_FORMAT + '"'),
        ("development_only", "true"),
        ("d", int_to_digits(q.d)),
        ("degree", int_to_digits(q.degree)),
        ("digits", int_to_digits(q.digits)),
        ("residual_sites", int_to_digits(q.residual_sites)),
        ("exterior_sites", int_to_digits(q.exterior_sites)),
        ("e0sq", rat(q.e0sq)),
        ("residual_sq", rats(q.residual_sq)),
        ("E", rat(q.E)),
        ("bernstein_sq", rats(q.bernstein_sq)),
        ("B2", rat(q.B2)),
        ("up_e0", rat(q.up_e0)),
        ("up_E", rat(q.up_E)),
        ("up_bernstein", rats(q.up_bernstein)),
        ("radius_gram", rat(q.radius_gram)),
        ("radius_l1", rat(q.radius_l1)),
    ]
    return ("{" + ",".join(f'"{key}":{val}' for key, val in members) + "}\n").encode("ascii")


def error_line(error_class: str) -> bytes:
    """The one line of section 7 for one of the six input classes."""
    if error_class not in EXIT_CODES:
        raise ValueError(f"no error line for the class {error_class!r}")
    return ('{"format":"' + ERROR_FORMAT + '","error":"' + error_class + '"}\n').encode("ascii")


# ---------------------------------------------------------------------------------------------------------------
# the library entry point and the command line (section 8)
# ---------------------------------------------------------------------------------------------------------------

def evaluate(raw: bytes) -> Outcome:
    """The library entry point: the input bytes in, the output line or the error class out (the outcomes of the
    command line for the same bytes on standard input). An internal failure is an exception, never an Outcome."""
    try:
        if len(raw) > MAX_BYTES:
            raise InputError("resource-limit", f"the input has more than {MAX_BYTES} bytes")
        line = output_line(quantities(validate(raw)))
    except InputError as e:
        return Outcome(EXIT_CODES[e.error_class], e.error_class, error_line(e.error_class), e.reason)
    return Outcome(0, None, line)


def _read(stream: BinaryIO) -> bytes:
    """At most MAX_BYTES + 1 bytes of the stream."""
    chunks: list[bytes] = []
    remaining = MAX_BYTES + 1
    while remaining > 0:
        chunk = stream.read(remaining)
        if not chunk:
            break
        chunks.append(chunk)
        remaining -= len(chunk)
    return b"".join(chunks)


def main(argv: Optional[Sequence[str]] = None) -> int:
    """`python3 -m oscint_cert.residual [PATH]`; returns the exit code (development only)."""
    args = list(sys.argv[1:] if argv is None else argv)
    try:
        if len(args) > 1:
            sys.stderr.write("usage: more than one argument\n" + USAGE)
            return EXIT_TRANSPORT_OR_USAGE
        if args and args[0] in ("-h", "--help"):
            sys.stdout.write(USAGE)
            sys.stdout.flush()
            return 0
        if args and args[0].startswith("-") and args[0] != "-":
            sys.stderr.write("usage: unknown option\n" + USAGE)
            return EXIT_TRANSPORT_OR_USAGE
        try:
            if not args or args[0] == "-":
                raw = _read(sys.stdin.buffer)
            else:
                with open(args[0], "rb") as stream:
                    raw = _read(stream)
        except (OSError, ValueError, AttributeError) as e:
            sys.stderr.write(f"transport: the input could not be read: {e}\n")
            return EXIT_TRANSPORT_OR_USAGE
        outcome = evaluate(raw)
        if outcome.error is not None:
            sys.stderr.write(f"{outcome.error}: {outcome.reason}\n")
        sys.stdout.buffer.write(outcome.stdout)
        sys.stdout.buffer.flush()
        return outcome.exit_code
    except Exception as e:  # a defect or an exhausted resource: never a success, never an input class
        try:
            sys.stderr.write(f"internal: {type(e).__name__}\n")
        except Exception:
            pass
        return EXIT_INTERNAL


if __name__ == "__main__":
    sys.exit(main())
