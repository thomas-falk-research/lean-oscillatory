# SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>
#
# SPDX-License-Identifier: Apache-2.0
"""Make and check certificates (contract: docs/contract/certificate-v0.md, revision 3, as amended by
docs/contract/certificate-v0.2.md, version 0.2 revision 1).

Trust boundary: `check_bytes` is the only public function whose verdict may be CERTIFIED. It takes the bytes of the
statement list (or a `PinnedRegistry`) and hashes them itself: no public function takes a statement mapping together
with a hash or a pin flag supplied by the caller (finding M-1 of the 2026-11-29 review). The internal `_check` and
`_check_bytes` do, for the command line and `oscint_cert.api`, which hash the list they parsed. It trusts nothing in the certificate: it
recomputes every number with exact rational arithmetic, looks the statement up in the statement list it is given, and
derives the list of assumptions itself. A producer, a wrapper or a display layer can never confer CERTIFIED.

The checker works in three phases, in the order of the rules of contract section 5:
  1. structure: every key, shape and lexeme of the certificate is examined (numerals lexically, so that no huge
     integer is built), and every defect is collected; if there is one, the verdict is REJECTED and nothing is
     computed;
  2. supported range: the length limits and the ranges of the UNRESOLVED column of contract section 4;
  3. only then the numerals are converted and the quantity is recomputed (`_compute`); a computation that cannot be
     completed for any reason of the checker's own is UNRESOLVED (contract 0.2, section 4), and so is an internal
     failure anywhere else after the certificate was parsed (contract 0.2, section 4, erratum L-7).

Before any of this, the bytes are bounded (contract 0.2, section 5): a certificate of more than 1 MiB or a statement
list of more than 8 MiB is a `TransportError`, which is not a verdict; the nesting depth (at most 32) is checked on
the text before the JSON parser builds any value; every string and key must be a sequence of Unicode scalar values
(contract 0.2, section 1).
"""
import copy
import hashlib
import json
import re

from . import CERT_FORMAT, CERT_FORMATS, VERDICT_FORMAT, __version__, hop, kernels, phase
from . import rational as R

PRODUCER = f"oscint-cert {__version__}"

# Assumptions are identified by key; their text lives here, never in a certificate.
ASSUMPTIONS = {
    "bessel-identification": "I(t, n) = 2 pi i^n J_n(t) for the lattice kernel (DLMF 10.9.2): proved on paper (L3), "
                             "validated numerically (L2), not machine-checked",
    "single-site-datum": "the initial datum is the unit vector at site 0 of the infinite lattice Z",
    "unit-l1-datum": "the bound is for a datum of l^1 norm 1 on the infinite lattice Z^d; a device is finite",
    "amplitude-one": "the bound is for the amplitude 1 on [a, b] (ampNorm = 1) and the phase t*omega(k) + xi*k, any xi",
    "single-site-datum-zd": "the initial datum is the unit vector at `source` on the infinite lattice Z^d; a device "
                            "is finite (a modelling assumption)",
    "sign-convention": "the equation is u' = iHu with (Hg)(x) = sum_z h(z) g(x - z); a physical Hamiltonian "
                       "i psi' = H_phys psi corresponds to h = -h_phys, and time is in the units of the coefficients "
                       "(a modelling assumption)",
}

# kind -> (statement label or None, assumption keys)
KINDS = {
    "bessel-j": (None, []),
    "lattice-population": ("LS-K", ["bessel-identification", "single-site-datum"]),
    "lattice-envelope": ("LS-D", ["unit-l1-datum"]),
    "vdc-hypothesis": ("S1.k", ["amplitude-one"]),
    # contract 0.2, section 8 (draft of revision 2): experimental and GATED, never CERTIFIED (hop.GATE)
    "hop-entry": ("HOP-E", ["single-site-datum-zd", "sign-convention"]),
}
GATED = {"hop-entry": hop.GATE}  # a constant, not an option: where rules 1 to 5 give CERTIFIED, UNRESOLVED instead
FORMAT_REQUIRED = {"hop-entry": "oscint-certificate/0.2"}
TOP_KEYS = {"format", "kind", "statement", "inputs", "claim", "assumptions", "producer"}


def kinds_table():
    """The kinds, their statements and their assumptions with the checker's text (the output of `kinds`)."""
    return {k: {"statement": lab, "assumptions": [{"key": x, "text": ASSUMPTIONS[x]} for x in asm]}
            for k, (lab, asm) in sorted(KINDS.items())}


class CertError(ValueError):
    pass


class TransportError(Exception):
    """The input was not read completely, or it is longer than its limit (contract 0.2, section 5). Not a verdict:
    the checker did not examine the input. The command line reports it with exit code 3."""


# ---- transport limits (contract 0.2, section 5) ----

CERT_LIMIT = 1048576          # bytes of a certificate (1 MiB)
STATEMENTS_LIMIT = 8388608    # bytes of a statement list (8 MiB)
MAX_DEPTH = 32                # nesting depth of a certificate or a statement list
MAX_REASONS = 64              # reasons in a verdict
MAX_REASON_LEN = 512          # Unicode scalar values per reason


def read_limited(stream, limit, what="input"):
    """At most limit + 1 bytes from the binary stream `stream`, never more: the bytes if there are at most `limit`,
    else TransportError (the stream is not read further, so a source that never ends is safe). A read that fails
    is a TransportError as well."""
    chunks, n = [], 0
    try:
        while n <= limit:
            b = stream.read(limit + 1 - n)
            if b is None:  # a non-blocking source with nothing to read now: not read completely
                raise TransportError(f"the {what} could not be read completely (non-blocking source)")
            if not b:
                break
            chunks.append(b)
            n += len(b)
    except OSError as e:
        raise TransportError(f"cannot read the {what}: {e}") from None
    if n > limit:
        raise TransportError(f"the {what} is longer than {limit} bytes (transport limit); it was not examined")
    return b"".join(chunks)


def read_file_limited(path, limit, what="input"):
    """`read_limited` on the file at `path` (also a pipe or a device). Any failure is a TransportError."""
    try:
        with open(path, "rb") as f:
            return read_limited(f, limit, what)
    except OSError as e:
        raise TransportError(f"cannot read the {what}: {e}") from None


def check_length(n, limit, what):
    """`n` bytes against the transport limit `limit` (contract 0.2, section 5)."""
    if n > limit:
        raise TransportError(f"the {what} is longer than {limit} bytes (transport limit); it was not examined")


def check_size(raw, limit, what):
    """Bytes in memory are measured before any parsing (contract 0.2, section 5)."""
    check_length(raw.nbytes if isinstance(raw, memoryview) else len(raw), limit, what)


# a JSON string (terminated, or unterminated: then the parser stops there), or a bracket
_DEPTH_TOKENS = re.compile(r'"(?:[^"\\]++|\\.)*+"|"|[\[\]{}]', re.DOTALL)


def depth_error(text, limit=MAX_DEPTH):
    """None, or a reason if the JSON text opens a bracket at depth limit + 1 (the top-level value has depth 1).
    Purely lexical, on the text, so that no value is built for a deep bracket (contract 0.2, section 5). For a valid
    JSON text the scan is exact; for an invalid one the parser fails anyway, never deeper than the scan allowed."""
    d = 0
    for m in _DEPTH_TOKENS.finditer(text):
        c = m.group()
        if c[0] == '"':
            if len(c) == 1:  # an unterminated string: the parser cannot get past it
                break
            continue
        if c in "[{":
            d += 1
            if d > limit:
                return f"JSON nested deeper than {limit} levels"
        elif d > 0:
            d -= 1
    return None


_SURROGATE = re.compile("[\ud800-\udfff]")


def text_defect(obj, limit=MAX_DEPTH):
    """None, or the first defect of a parsed JSON value (or a Python object handed to `check`): an array or object
    at depth limit + 1, or a string or key that is not a sequence of Unicode scalar values (a lone surrogate
    escape, contract 0.2, section 1). Iterative, and it terminates on cyclic Python objects (through the depth)."""
    stack = [(obj, 1)]
    while stack:
        v, d = stack.pop()
        if isinstance(v, str):
            if not v.isascii() and _SURROGATE.search(v):
                return "a string is not a sequence of Unicode scalar values (a lone surrogate escape)"
        elif isinstance(v, (dict, list, tuple)):
            if d > limit:
                return f"nested deeper than {limit} levels"
            if isinstance(v, dict):
                for k, x in v.items():
                    if isinstance(k, str) and not k.isascii() and _SURROGATE.search(k):
                        return "a key is not a sequence of Unicode scalar values (a lone surrogate escape)"
                    stack.append((x, d + 1))
            else:
                stack.extend((x, d + 1) for x in v)
    return None


def cap_reasons(reasons):
    """At most 64 reasons of at most 512 characters each (contract 0.2, section 5): beyond 64, the first 63 and one
    reason that says how many were omitted; a longer reason is cut to 511 characters and '…'."""
    out = [r if len(r) <= MAX_REASON_LEN else r[:MAX_REASON_LEN - 1] + "\u2026" for r in reasons]
    if len(out) > MAX_REASONS:
        more = len(out) - (MAX_REASONS - 1)
        out = out[:MAX_REASONS - 1] + [f"{more} further reasons omitted"]
    return out


class _Lexeme:
    """A JSON number token that the contract rejects wherever it occurs, kept as its text (never converted): it is
    not an int, a str or a bool, so every check of a certificate refuses it in its context."""
    __slots__ = ("text",)

    def __init__(self, text):
        self.text = text

    def __repr__(self):
        return self.text if len(self.text) <= 60 else self.text[:60] + f"... ({len(self.text)} characters)"


class JsonFloat(_Lexeme):
    """A JSON number with a fraction or an exponent (`1.0`, `1e400`, `-0.0`): rejected (contract section 2). Never
    converted to a float, so no check depends on float overflow or rounding."""


class OversizeInt(_Lexeme):
    """A JSON integer of more than 300 digits: malformed (contract section 2). Never converted to an int."""


INT_DIGITS = 300
BIG = 10**INT_DIGITS  # a JSON integer is well-formed only if |v| < BIG, i.e. it has at most 300 digits


def _parse_int(text):
    digits = len(text) - text.startswith("-")
    return OversizeInt(text) if digits > INT_DIGITS else int(text)


def _no_duplicates(pairs):
    d = {}
    for k, v in pairs:
        if k in d:
            raise CertError(f"duplicate key {R.show(k)}")
        d[k] = v
    return d


def _no_constants(name):
    raise CertError(f"{name} is not allowed")


def _bounded_text(text):
    err = depth_error(text)
    if err is not None:
        raise CertError(err)
    return text


def _scalar_values(v):
    err = text_defect(v)
    if err is not None:
        raise CertError(err)
    return v


def _list_int(text):
    if len(text) - text.startswith("-") > INT_DIGITS:
        raise CertError(f"a number of more than {INT_DIGITS} digits")
    return int(text)


def _list_float(text):
    raise CertError(f"a number with a fraction or an exponent ({R.show(text)})")


def loads_strict(text):
    """JSON with duplicate keys, NaN and Infinity refused (contract section 3), nesting at most 32 (checked on the
    text first), Unicode scalar values only (contract 0.2, sections 1 and 5), and every number an integer of at most
    300 digits without fraction or exponent (contract 0.2, section 5, "Statement lists", erratum L-1). Used for the
    statement list."""
    return _scalar_values(json.loads(_bounded_text(text), object_pairs_hook=_no_duplicates,
                                     parse_constant=_no_constants, parse_int=_list_int, parse_float=_list_float))


def loads_certificate(text):
    """`loads_strict`, and in addition: a JSON float becomes a `JsonFloat` and an integer of more than 300 digits an
    `OversizeInt`, both refused by the checks in their context; no number token is converted unless it is an
    integer of at most 300 digits (so the interpreter's limit on integer-string conversion never decides). A lone
    surrogate anywhere is a CertError, like a duplicate key: the text is not a JSON value under contract 0.2, and
    the verdict's kind is null (contract 0.2, section 3, erratum L-2)."""
    return _scalar_values(json.loads(_bounded_text(text), object_pairs_hook=_no_duplicates,
                                     parse_constant=_no_constants, parse_int=_parse_int, parse_float=JsonFloat))


def parse_statements(raw):
    """The statement list from its bytes, as {label: entry}, and the SHA-256 of the bytes. More than 8 MiB is a
    TransportError (measured before anything is parsed); any other defect is a CertError. The list is usable only if
    `statements` is an array of objects, each with non-empty string `label`, `name` and `commitment`, labels
    distinct, and every number in it an integer of at most 300 digits."""
    check_size(raw, STATEMENTS_LIMIT, "statement list")
    try:
        data = loads_strict(raw.decode("utf-8"))
        if not isinstance(data, dict) or data.get("format") != "oscint-statements 1":
            raise CertError("unknown statement-list format")
        entries = data["statements"]
        if not isinstance(entries, list) or not all(isinstance(e, dict) for e in entries):
            raise CertError("unusable statement list: 'statements' must be an array of objects")
        out = {}
        for s in entries:
            if not all(isinstance(s.get(k), str) and s.get(k) for k in ("label", "name", "commitment")):
                raise CertError("a statement entry lacks label, name or commitment")
            if s["label"] in out:
                raise CertError(f"duplicate statement label {R.show(s['label'])}")
            out[s["label"]] = s
    except (ValueError, KeyError, TypeError, AttributeError, RecursionError) as e:
        if isinstance(e, CertError):
            raise
        raise CertError(f"unusable statement list: {e}") from None
    return out, hashlib.sha256(raw).hexdigest()


def load_statements(path):
    """The statement list as {label: entry} and the SHA-256 of the file's bytes. At most 8 MiB + 1 bytes are read;
    more, or a read that fails, is a TransportError; any other defect is a CertError."""
    return parse_statements(read_file_limited(path, STATEMENTS_LIMIT, "statement list"))


INPUT_LEN = 100  # input numerals longer than this are beyond the computation budget (UNRESOLVED)


# ---- phase 1: structure (REJECTED). Each function returns None or the first defect it finds; none computes. ----

def _int_finding(v, name, lo=None):
    """A JSON integer of at most 300 digits (and at least lo)."""
    if isinstance(v, bool) or not isinstance(v, int) or not -BIG < v < BIG or (lo is not None and v < lo):
        lo_txt = "" if lo is None else f", at least {lo}"
        return f"{name}: a JSON integer is required{lo_txt}, of at most 300 digits"
    return None


def _num_finding(v, name):
    """A string holding a well-formed numeral, whatever its length."""
    if not isinstance(v, str):
        return f"{name}: a string holding an exact rational is required"
    err = R.numeral_error(v)
    return None if err is None else f"{name}: {err}"


def _enclosure_finding(obj, name):
    if not isinstance(obj, dict) or set(obj) != {"lo", "hi"}:
        return f"{name}: an object with exactly 'lo' and 'hi' is required"
    f = _num_finding(obj["lo"], name + ".lo") or _num_finding(obj["hi"], name + ".hi")
    if f:
        return f
    # None (undecided, contract 0.2 section 2 step 3): a fraction is involved, a numeral is longer than 4000
    # characters and the signs are equal and nonzero; phase 2 then reports the length limit as UNRESOLVED
    if R.compare_numerals(obj["lo"], obj["hi"]) == 1:
        return f"{name}: lo exceeds hi"
    return None


_INPUT_KEYS = {
    "bessel-j": ("n", "x"),
    "lattice-population": ("n", "t"),
    "lattice-envelope": ("d", "t"),
    "vdc-hypothesis": ("phase", "order", "a", "b", "mu", "t"),
    "hop-entry": ("d", "hops", "t", "degree", "source", "target", "domain", "digits"),
}
HOP_CLAIM_KEYS = ("re", "im", "amplitude", "probability")


def _numeral_negation(s):
    return s[1:] if s.startswith("-") else "-" + s


def _numerals_equal(s, t):
    """True or False as the two well-formed numerals have equal values, decided like a condition of contract 0.2
    section 2 (exactly when both have at most 4000 characters, else from the text: signs, then the digits of
    integers and decimals); None when undecided (a fraction is involved and one is longer than 4000 characters:
    the length limit then gives UNRESOLVED in phase 2)."""
    a, b = R.numeral_sign(s), R.numeral_sign(t)
    if a != b:
        return False
    if a == 0:
        return True
    if len(s) <= R.MAX_NUMERAL and len(t) <= R.MAX_NUMERAL:
        return R.parse_rational(s) == R.parse_rational(t)
    if "/" in s or "/" in t:
        return None
    return R._magnitude_key(s.lstrip("-")) == R._magnitude_key(t.lstrip("-"))


def _site_finding(v, name, d):
    if not isinstance(v, list):
        return f"{name}: an array of {d} JSON integers is required"
    if len(v) != d:
        return f"{name}: wrong length (an array of d = {d} integers is required)"
    for j, x in enumerate(v):
        f = _int_finding(x, f"{name}[{j}]")
        if f:
            return f
    return None


def _hop_inputs_finding(inputs):
    """Contract 0.2 section 8, the REJECTED column of the inputs table (after the key set was checked)."""
    f = _int_finding(inputs["d"], "d", 0) or _int_finding(inputs["degree"], "degree", 0) or \
        _int_finding(inputs["digits"], "digits", 1) or _num_finding(inputs["t"], "t")
    if f:
        return f
    if inputs["digits"] > hop.MAX_DIGITS:
        return f"digits: must be between 1 and {hop.MAX_DIGITS}"
    dom = inputs["domain"]
    if not (isinstance(dom, dict) and set(dom) == {"type"} and isinstance(dom["type"], str) and
            dom["type"] == "infinite"):
        return 'domain: exactly {"type": "infinite"} (open and periodic boxes are not defined in this revision)'
    d = inputs["d"]
    f = _site_finding(inputs["source"], "source", d) or _site_finding(inputs["target"], "target", d)
    if f:
        return f
    hops = inputs["hops"]
    if not isinstance(hops, list):
        return "hops: an array of objects with exactly z, re, im is required"
    table = {}
    for i, e in enumerate(hops):
        if not isinstance(e, dict) or set(e) != {"z", "re", "im"}:
            return f"hops[{i}]: an object with exactly z, re, im is required"
        f = _site_finding(e["z"], f"hops[{i}].z", d) or _num_finding(e["re"], f"hops[{i}].re") or \
            _num_finding(e["im"], f"hops[{i}].im")
        if f:
            return f
        z = tuple(e["z"])
        if z in table:
            return f"hops: two entries with the offset {R.show(list(z))}"
        table[z] = (e["re"], e["im"])
    for z, (re, im) in table.items():  # Hermitian: h(-z) = conj h(z) for every z; im = 0 at z = 0
        mz = tuple(-x for x in z)
        if mz not in table:
            return f"hops: not Hermitian (no entry with the offset {R.show(list(mz))}, the negative of " \
                   f"{R.show(list(z))})"
        re2, im2 = table[mz]
        if _numerals_equal(re2, re) is False or _numerals_equal(im2, _numeral_negation(im)) is False:
            return f"hops: not Hermitian (h(-z) is not the conjugate of h(z) at z = {R.show(list(z))})"
    return None


def _hop_claim_finding(claim):
    if not isinstance(claim, dict) or set(claim) != set(HOP_CLAIM_KEYS):
        return "hop-entry claim: exactly re, im, amplitude, probability"
    for k in HOP_CLAIM_KEYS:
        f = _enclosure_finding(claim[k], f"claim.{k}")
        if f:
            return f
    return None


def _hop_inputs_range(inputs):
    """Contract 0.2 section 8, the UNRESOLVED column, and the numeral limit of rev 3 section 2 for the inputs."""
    _soft(inputs["d"], "d", hop.MAX_D)
    if len(inputs["hops"]) > hop.MAX_HOPS:
        raise R.Unresolved(f"hops: more than {hop.MAX_HOPS} entries")
    for e in inputs["hops"]:
        for x in e["z"]:
            _soft(x, "a coordinate of z", hop.MAX_OFFSET)
    _soft(inputs["degree"], "degree", hop.MAX_DEGREE)
    for name in ("source", "target"):
        for x in inputs[name]:
            _soft(x, f"a coordinate of {name}", hop.MAX_SITE)
    _length(inputs["t"], "t", INPUT_LEN)
    for i, e in enumerate(inputs["hops"]):
        _length(e["re"], f"hops[{i}].re", INPUT_LEN)
        _length(e["im"], f"hops[{i}].im", INPUT_LEN)


def _hop_values(inputs):
    return {"d": inputs["d"], "t": R.parse_rational(inputs["t"]), "degree": inputs["degree"],
            "digits": inputs["digits"], "source": tuple(inputs["source"]), "target": tuple(inputs["target"]),
            "hops": [(tuple(e["z"]), R.parse_rational(e["re"]), R.parse_rational(e["im"])) for e in inputs["hops"]]}


def _inputs_finding(kind, inputs):
    """Contract section 4, the REJECTED column, for the inputs of a known kind."""
    if not isinstance(inputs, dict):
        return "inputs: an object is required"
    keys = _INPUT_KEYS[kind]
    if set(inputs) != set(keys):
        return f"{kind} inputs: exactly {', '.join(keys)}"
    if kind in ("bessel-j", "lattice-population"):
        return _int_finding(inputs["n"], "n") or _num_finding(inputs[keys[1]], keys[1])
    if kind == "hop-entry":
        return _hop_inputs_finding(inputs)
    if kind == "lattice-envelope":
        f = _num_finding(inputs["t"], "t") or _int_finding(inputs["d"], "d", 0)
        if f:
            return f
        if R.numeral_sign(inputs["t"]) == 0:
            return "lattice-envelope: t = 0 is excluded by the statement"
        return None
    # vdc-hypothesis
    f = _int_finding(inputs["order"], "order", 2)
    for k in ("a", "b", "mu", "t"):
        f = f or _num_finding(inputs[k], k)
    if f:
        return f
    # compare_numerals is None (undecided, contract 0.2 section 2 step 3) only when a fraction is involved, a numeral
    # is longer than 4000 characters (so longer than 100: UNRESOLVED in phase 2) and the signs are equal and nonzero
    if R.compare_numerals(inputs["a"], inputs["b"]) == 1 or R.numeral_sign(inputs["mu"]) <= 0 or \
            R.numeral_sign(inputs["t"]) <= 0:
        return "vdc-hypothesis: need a <= b, mu > 0, t > 0"
    return phase.phase_error(inputs["phase"])


def _claim_box(kind, claim):
    return (claim["bound"], "claim.bound") if kind == "vdc-hypothesis" else (claim, "claim")


def _claim_finding(kind, claim):
    if kind == "hop-entry":
        return _hop_claim_finding(claim)
    if kind == "vdc-hypothesis":
        if not isinstance(claim, dict) or set(claim) != {"holds", "bound"} or claim["holds"] is not True:
            return "vdc-hypothesis claim: exactly holds (true) and bound"
    return _enclosure_finding(*_claim_box(kind, claim))


def _statement_finding(label, st, statements):
    if label is None:
        return "this kind carries no statement" if st is not None else None
    s = statements.get(label)
    if s is None:
        return f"statement {label} is not in the statement list"
    if not isinstance(st, dict) or set(st) != {"label", "name", "commitment"}:
        return "statement: exactly label, name, commitment"
    if not all(isinstance(st[k], str) for k in st) or \
            (st["label"], st["name"], st["commitment"]) != (label, s["name"], s["commitment"]):
        return "statement label, name or commitment does not match the statement list"
    return None


def _structure(cert, statements):
    """Every structural defect of a certificate object (contract section 5, rule 1), in a fixed order; [] if none.
    Each part is examined even when another part is defective; a part that depends on the kind is examined only
    when the kind is known."""
    found = []

    def note(f):
        if f:
            found.append(f)

    if set(cert) != TOP_KEYS:
        note(f"top-level keys must be exactly {sorted(TOP_KEYS)}")
    if "format" in cert and not (isinstance(cert["format"], str) and cert["format"] in CERT_FORMATS):
        note(f"format must be one of {', '.join(repr(f) for f in CERT_FORMATS)}")
    if "producer" in cert and not isinstance(cert["producer"], str):
        note("producer must be a string")
    kind = cert.get("kind")
    if not isinstance(kind, str) or kind not in KINDS:
        note(f"unknown kind {R.show(kind)}")
        return found
    label, assumptions = KINDS[kind]
    if kind in FORMAT_REQUIRED and "format" in cert and cert["format"] in CERT_FORMATS and \
            cert["format"] != FORMAT_REQUIRED[kind]:
        note(f"{kind} requires format {FORMAT_REQUIRED[kind]!r}")
    if "assumptions" in cert and cert["assumptions"] != assumptions:
        note(f"assumptions must be exactly {assumptions}")
    if "statement" in cert:
        note(_statement_finding(label, cert["statement"], statements))
    if "inputs" in cert:
        note(_inputs_finding(kind, cert["inputs"]))
    if "claim" in cert:
        note(_claim_finding(kind, cert["claim"]))
    return found


# ---- phase 2: supported range (UNRESOLVED), for a certificate without structural defect. Nothing is computed. ----

def _soft(v, name, soft_hi):
    if abs(v) > soft_hi:
        raise R.Unresolved(f"{name}: beyond the supported range (|{name}| <= {soft_hi})")


def _length(v, name, max_len):
    if len(v) > max_len:
        raise R.Unresolved(f"{name}: numeral longer than {max_len} characters (computation budget)")


def _inputs_range(kind, inputs):
    """Contract section 4, the UNRESOLVED column, as far as it is decided before any computation (|x| > 400 and
    |freq| times an end of the interval above 64 are decided at the start of the computation)."""
    if kind == "hop-entry":
        _hop_inputs_range(inputs)
    elif kind in ("bessel-j", "lattice-population"):
        _soft(inputs["n"], "n", kernels.MAX_ORDER)
        k = _INPUT_KEYS[kind][1]
        _length(inputs[k], k, INPUT_LEN)
    elif kind == "lattice-envelope":
        _length(inputs["t"], "t", INPUT_LEN)
        _soft(inputs["d"], "d", 64)
    else:
        _soft(inputs["order"], "order", 16)
        for k in ("a", "b", "mu", "t"):
            _length(inputs[k], k, INPUT_LEN)
        phase.phase_range(inputs["phase"])


def _claim_range(kind, claim):
    if kind == "hop-entry":
        for k in HOP_CLAIM_KEYS:
            _length(claim[k]["lo"], f"claim.{k}.lo", R.MAX_NUMERAL)
            _length(claim[k]["hi"], f"claim.{k}.hi", R.MAX_NUMERAL)
        return
    box, name = _claim_box(kind, claim)
    _length(box["lo"], name + ".lo", R.MAX_NUMERAL)
    _length(box["hi"], name + ".hi", R.MAX_NUMERAL)


# ---- phase 3: values and computation, for a certificate that passed phases 1 and 2. ----

def _values(kind, inputs):
    """The inputs as exact numbers (Fraction; integers stay int)."""
    if kind == "hop-entry":
        return _hop_values(inputs)
    if kind == "vdc-hypothesis":
        v = {k: R.parse_rational(inputs[k]) for k in ("a", "b", "mu", "t")}
        v["order"] = inputs["order"]
        v["terms"] = phase.parse_phase(inputs["phase"])
        return v
    i, r = _INPUT_KEYS[kind]
    return {i: inputs[i], r: R.parse_rational(inputs[r])}


def _compute(kind, v, digits):
    """Recompute the certified quantity from validated values. Returns a dict of named results; raises R.Unresolved
    when the computation leaves the supported range or the budget."""
    if kind == "bessel-j":
        return {"enclosure": kernels.bessel_j(v["n"], v["x"], digits)}
    if kind == "lattice-population":
        return {"enclosure": kernels.population(v["n"], v["t"], digits)}
    if kind == "lattice-envelope":
        return {"enclosure": kernels.ls_d_envelope(v["d"], v["t"], digits)}
    status, detail = phase.check_lower_bound(v["terms"], v["order"], v["a"], v["b"], v["mu"], min(digits, 24))
    return {"hypothesis": status, "detail": detail, "enclosure": phase.vdc_bound(v["order"], v["mu"], v["t"], digits)}


def _enc(i, digits=80):
    """An enclosure for printing: rounded outward to multiples of 10^-digits, so its size is bounded."""
    r = R.round_out(i, digits)
    return {"lo": R.fmt(r[0]), "hi": R.fmt(r[1])}


def make(kind, inputs, statements, digits=30):
    """Produce a certificate. The producer is not trusted; `check` decides. Raises CertError for inputs in the
    REJECTED column of contract section 4 (or an unknown kind), R.Unresolved for inputs in the UNRESOLVED column or
    beyond the budget, and CertError when the hypothesis of vdc-hypothesis is not established."""
    if not isinstance(kind, str) or kind not in KINDS:
        raise CertError(f"unknown kind {R.show(kind)}")
    label, assumptions = KINDS[kind]
    f = text_defect(inputs) or _inputs_finding(kind, inputs)
    if f:
        raise CertError(f)
    _inputs_range(kind, inputs)
    stmt = None
    if label is not None:
        s = statements.get(label)
        if s is None:
            raise CertError(f"statement {label} is not in the statement list")
        stmt = {"label": label, "name": s["name"], "commitment": s["commitment"]}
    if kind == "hop-entry":
        claim = _hop_claim(_values(kind, inputs))
        return {"format": FORMAT_REQUIRED[kind], "kind": kind, "statement": stmt, "inputs": copy.deepcopy(inputs),
                "claim": claim, "assumptions": list(assumptions), "producer": PRODUCER}
    res = _compute(kind, _values(kind, inputs), digits)
    claim = dict(_enc(res["enclosure"], digits))
    if kind == "vdc-hypothesis":
        if res["hypothesis"] != "PASS":
            raise CertError(f"hypothesis not established: {res['hypothesis']} {json.dumps(res['detail'])}")
        claim = {"holds": True, "bound": _enc(res["enclosure"], digits)}
    return {"format": CERT_FORMAT, "kind": kind, "statement": stmt, "inputs": copy.deepcopy(inputs), "claim": claim,
            "assumptions": list(assumptions), "producer": PRODUCER}


def _hop_claim(v):
    """The producer's claim for hop-entry (contract 0.2, section 8, revision 2, item 5): the checker's own four
    enclosures at the certificate's `digits`, each rounded outward to `digits` decimal places and written as the
    shortest finite decimal (an integer when it is one). A zero-width claim results only when the enclosure is that
    point. R.Unresolved when the computation is beyond the budget, or (outside the envelope only) when an end needs
    a numeral longer than 4000 characters."""
    dg = v["digits"]
    pr, pi, r = hop.centre_and_radius(v)
    enc = hop.enclosures(pr, pi, r, dg)
    claim = {}
    for k in HOP_CLAIM_KEYS:
        lo, hi = hop.round_outward(enc[k], dg)
        claim[k] = {"lo": hop.decimal_numeral(lo, dg), "hi": hop.decimal_numeral(hi, dg)}
        for end in ("lo", "hi"):
            if len(claim[k][end]) > R.MAX_NUMERAL:
                raise R.Unresolved(f"hop-entry: the {k} enclosure needs a numeral longer than "
                                   f"{R.MAX_NUMERAL} characters")
    return claim


def _check_hop(cert, extra, unproved):
    """Rules 2 to 6 for hop-entry (contract 0.2, section 8), for a certificate that passed rule 1. The gate is
    applied last: where rules 1 to 5 would give CERTIFIED, the verdict is UNRESOLVED with the gate's reason."""
    try:
        _hop_inputs_range(cert["inputs"])
        _claim_range("hop-entry", cert["claim"])
        claimed = {k: (R.parse_rational(cert["claim"][k]["lo"]), R.parse_rational(cert["claim"][k]["hi"]))
                   for k in HOP_CLAIM_KEYS}
        v = _hop_values(cert["inputs"])
    except R.Unresolved as e:
        return _verdict("UNRESOLVED", cert, [str(e)], extra)
    except Exception as e:  # noqa: BLE001 -- well-formed: a limit of the checker (contract 0.2, section 4)
        return _verdict("UNRESOLVED", cert, [_failed(e)], extra)
    digits = v["digits"]
    try:
        pr, pi, r = hop.centre_and_radius(v)
    except R.Unresolved as e:
        return _verdict("UNRESOLVED", cert, [str(e)], extra)
    except Exception as e:  # noqa: BLE001
        return _verdict("UNRESOLVED", cert, [_failed(e)], extra)
    for dg in (digits, hop.recompute_digits(digits)):
        try:
            enc = hop.enclosures(pr, pi, r, dg)
            extra["recomputed"] = {k: _enc(enc[k]) for k in HOP_CLAIM_KEYS}
        except R.Unresolved as e:
            return _verdict("UNRESOLVED", cert, [str(e)], extra)
        except Exception as e:  # noqa: BLE001
            return _verdict("UNRESOLVED", cert, [_failed(e)], extra)
        disjoint = [k for k in HOP_CLAIM_KEYS if R.disjoint(claimed[k], enc[k])]
        if disjoint:
            return _verdict("REJECTED", cert, [f"the claimed {k} enclosure is disjoint from the recomputed one"
                                               for k in disjoint], extra)
        if all(R.contains(claimed[k], enc[k]) for k in HOP_CLAIM_KEYS):
            # rule 5 before the gate (revision 2, item 2): an unproved statement is the reason; else the gate's
            return _verdict("UNRESOLVED", cert, [unproved] if unproved else [GATED["hop-entry"]], extra)
    narrow = [k for k in HOP_CLAIM_KEYS if not R.contains(claimed[k], enc[k])]
    return _verdict("UNRESOLVED", cert, [f"the claimed {k} enclosure neither contains nor is disjoint from the "
                                         "recomputed one" for k in narrow], extra)


def _known_kind(cert):
    """The certificate's kind if it is a kind of contract section 4, else None (contract 0.2, section 3)."""
    kind = cert.get("kind") if isinstance(cert, dict) else None
    return kind if isinstance(kind, str) and kind in KINDS else None


def _verdict(status, cert, reasons, extra=None):
    kind = _known_kind(cert)
    if status == "CERTIFIED" and kind in GATED:  # second guard of the gate (the first is in _check_hop)
        status, reasons = "UNRESOLVED", list(reasons) + [GATED[kind]]
    v = {"format": VERDICT_FORMAT, "status": status, "kind": _known_kind(cert),
         "reasons": cap_reasons(reasons), "checker": PRODUCER, "statements_sha256": None, "statement": None,
         "numeric_rung": None, "assumptions": None, "recomputed": None, "hypothesis": None,
         "certificate_sha256": None, "statements_pinned": False}
    v.update(extra or {})
    return v


def _failed(e):
    return (f"the computation could not be completed (a limit of the checker, not a defect of the certificate): "
            f"{type(e).__name__}: {e}")


def _internal(e):
    return (f"internal failure of the checker (a defect of the checker, not a verdict on the certificate): "
            f"{type(e).__name__}: {e}")


def _check(cert, statements, statements_sha256, digits=30):
    """The checker on a parsed certificate, against a statement mapping whose hash the CALLER vouches for: internal
    (the command line and `oscint_cert.api` pass the hash of the bytes they parsed). Returns a verdict whose status
    is CERTIFIED, REJECTED or UNRESOLVED; an internal failure outside the computation is UNRESOLVED (contract 0.2,
    section 4, erratum L-7), never REJECTED, CERTIFIED or an exception."""
    try:
        return _check_object(cert, statements, statements_sha256, digits)
    except Exception as e:  # noqa: BLE001 -- a defect of the checker: never CERTIFIED, never REJECTED
        try:  # echo a known kind only for a value that is a JSON value under contract 0.2 (section 3)
            safe = cert if isinstance(cert, dict) and text_defect(cert) is None else {}
        except Exception:  # noqa: BLE001
            safe = {}
        return _verdict("UNRESOLVED", safe, [_internal(e)], {"statements_sha256": statements_sha256})


def _check_object(cert, statements, statements_sha256, digits):
    if not isinstance(cert, dict):
        return _verdict("REJECTED", {}, ["certificate is not an object"], {"statements_sha256": statements_sha256})
    # phase 1: structure. Nothing below runs unless the whole certificate is well-formed.
    text = text_defect(cert)  # depth and Unicode scalar values (contract 0.2, sections 1 and 5)
    if text is not None:  # not a JSON value under contract 0.2: kind null (section 3, erratum L-2)
        return _verdict("REJECTED", {}, [f"malformed certificate: {text}"], {"statements_sha256": statements_sha256})
    found = _structure(cert, statements)  # an exception here is an internal failure (UNRESOLVED), see _check
    if found:
        return _verdict("REJECTED", cert, [f"malformed certificate: {f}" for f in found],
                        {"statements_sha256": statements_sha256})
    kind = cert["kind"]
    label, assumptions = KINDS[kind]
    extra = {"statements_sha256": statements_sha256, "numeric_rung": "L2 (exact rational arithmetic)",
             "assumptions": [{"key": k, "text": ASSUMPTIONS[k]} for k in assumptions], "statement": None}
    unproved = None
    if label is not None:
        s = statements[label]
        pb = s.get("proved_by")
        proved = isinstance(pb, str) and pb != ""
        # one predicate for the rung and for rule 5; a proved_by that is not a string is not echoed (a JSON float
        # such as 1e400 in the list would otherwise print as the non-JSON token Infinity)
        extra["statement"] = {"label": label, "name": s["name"], "commitment": s["commitment"],
                              "proved_by": pb if isinstance(pb, str) else None,
                              "rung": "L4 (machine-checked; fidelity reviewed by AI referees, not yet by a human "
                                      "expert)" if proved else "stated, not proved"}
        if not proved:
            unproved = f"statement {label} has no machine-checked proof in this statement list"
    if kind == "hop-entry":
        return _check_hop(cert, extra, unproved)
    # phase 2: supported range. Nothing is compared, nothing is computed.
    try:
        _inputs_range(kind, cert["inputs"])
        _claim_range(kind, cert["claim"])
        box, name = _claim_box(kind, cert["claim"])
        claimed = (R.parse_rational(box["lo"]), R.parse_rational(box["hi"]))
        values = _values(kind, cert["inputs"])
    except R.Unresolved as e:
        return _verdict("UNRESOLVED", cert, [str(e)], extra)
    except Exception as e:  # noqa: BLE001 -- well-formed (rule 1 passed): a limit of the checker (contract 0.2, s. 4)
        return _verdict("UNRESOLVED", cert, [_failed(e)], extra)
    # phase 3: recompute, then the rules 3 to 6 of contract section 5.
    last = None
    for dg in (digits, 2 * digits):
        try:
            res = _compute(kind, values, dg)
            recomputed = _enc(res["enclosure"])
            if kind == "vdc-hypothesis":
                hyp = {"status": res["hypothesis"], "detail": res["detail"]}
                json.dumps(hyp, allow_nan=False)  # a detail that cannot be printed is a limit of the checker
        except R.Unresolved as e:
            return _verdict("UNRESOLVED", cert, [str(e)], extra)
        except RecursionError:
            return _verdict("UNRESOLVED", cert, ["computation budget exceeded"], extra)
        except Exception as e:  # noqa: BLE001 -- the certificate is well-formed: a limit of the checker, not of it
            return _verdict("UNRESOLVED", cert, [_failed(e)], extra)
        if kind == "vdc-hypothesis":
            extra["hypothesis"] = hyp
            if res["hypothesis"] == "FAIL":
                return _verdict("REJECTED", cert, ["the hypothesis fails at an exhibited point"], extra)
            if res["hypothesis"] != "PASS":
                why = res["detail"].get("reason", "no reason recorded")
                return _verdict("UNRESOLVED", cert, [f"the hypothesis could not be decided: {why}"], extra)
        extra["recomputed"] = recomputed
        if R.contains(claimed, res["enclosure"]):
            if unproved:
                return _verdict("UNRESOLVED", cert, [unproved], extra)
            return _verdict("CERTIFIED", cert, [], extra)
        if R.disjoint(claimed, res["enclosure"]):
            return _verdict("REJECTED", cert, ["the claimed enclosure is disjoint from the recomputed one"], extra)
        last = "the claimed enclosure neither contains nor is disjoint from the recomputed one"
    # the claim cuts through the true value's enclosure at both precisions: it is too narrow to be confirmed
    return _verdict("UNRESOLVED", cert, [last], extra)


def _check_bytes(raw, statements, statements_sha256, digits=30, pinned=False):
    """Internal: the checker on the bytes of a certificate, against a statement mapping whose hash and pin the CALLER
    vouches for; the one function behind `python -m oscint_cert check`, `oscint_cert.api.verify_bytes` and the public
    `check_bytes`, each of which hashes the list it parsed. More than 1 MiB is a TransportError, raised before
    anything is parsed or hashed (no verdict). Bytes that are not a JSON value under contract 0.2 (invalid UTF-8, a
    lone surrogate, depth over 32, a duplicate key, a grammar error) give REJECTED with kind null; `pinned` is
    recorded as `statements_pinned`, and `certificate_sha256` is the SHA-256 of `raw`."""
    check_size(raw, CERT_LIMIT, "certificate")
    try:
        cert = loads_certificate(raw.decode("utf-8"))
    except (json.JSONDecodeError, UnicodeDecodeError, CertError) as e:
        v = _verdict("REJECTED", {}, [f"not strict JSON in UTF-8: {e}"], {"statements_sha256": statements_sha256})
    except Exception as e:  # noqa: BLE001 -- not a property of the text: a defect of the checker (erratum L-7)
        v = _verdict("UNRESOLVED", {}, [_internal(e)], {"statements_sha256": statements_sha256})
    else:
        v = _check(cert, statements, statements_sha256, digits)
    v["statements_pinned"] = bool(pinned)
    v["certificate_sha256"] = hashlib.sha256(raw).hexdigest()
    return v


def check_bytes(raw, statement_list, *, digits=30, expected_sha256=None):
    """The checker, as a library function: the verdict (a dict, exactly what `python -m oscint_cert check` prints)
    for the certificate whose bytes are `raw`, against `statement_list`, which is either the statement list's BYTES,
    parsed and hashed here (pinned if `expected_sha256` is given: the list must have that SHA-256, any letter case),
    or a `oscint_cert.api.PinnedRegistry` (which carries its own pin; `expected_sha256` must then be None). No
    statement mapping, hash or pin flag is taken from the caller. More than 1 MiB of certificate or 8 MiB of list is
    a TransportError; an unusable list, or one without the expected hash, is a CertError; bad certificate content is
    a REJECTED verdict."""
    from .api import PinnedRegistry  # imported here: api imports this module
    if not isinstance(raw, (bytes, bytearray, memoryview)):
        raise TypeError(f"raw must be bytes, not {type(raw).__name__}")
    check_size(raw, CERT_LIMIT, "certificate")
    if isinstance(digits, bool) or not isinstance(digits, int) or not 10 <= digits <= 200:
        raise ValueError("digits must be an integer between 10 and 200")
    if type(statement_list) is PinnedRegistry:
        if expected_sha256 is not None:
            raise TypeError("a PinnedRegistry carries its own pin: pass expected_sha256 to PinnedRegistry instead")
        statements, sha, pinned = statement_list._state()
    elif isinstance(statement_list, (bytes, bytearray, memoryview)):
        if expected_sha256 is not None and not isinstance(expected_sha256, str):
            raise TypeError("expected_sha256 must be a string or None")
        check_size(statement_list, STATEMENTS_LIMIT, "statement list")
        statements, sha = parse_statements(bytes(statement_list))
        if expected_sha256 is not None and expected_sha256.lower() != sha:
            raise CertError(f"the statement list has SHA-256 {sha}, not the expected {expected_sha256}")
        pinned = expected_sha256 is not None
    else:
        raise TypeError("statement_list must be the statement list's bytes or a PinnedRegistry, not "
                        f"{type(statement_list).__name__}")
    return _check_bytes(bytes(raw), statements, sha, digits, pinned=pinned)
