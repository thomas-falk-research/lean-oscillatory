# SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>
#
# SPDX-License-Identifier: Apache-2.0
"""Make and check certificates (contract: docs/contract/certificate-v0.md).

Trust boundary: `check` is the only function whose verdict may be CERTIFIED. It trusts nothing in the certificate: it
recomputes every number with exact rational arithmetic, looks the statement up in the statement list it is given, and
derives the list of assumptions itself. A producer, a wrapper or a display layer can never confer CERTIFIED.

`check` works in three phases, in the order of the rules of contract section 5:
  1. structure: every key, shape and lexeme of the certificate is examined (numerals lexically, so that no huge
     integer is built), and every defect is collected; if there is one, the verdict is REJECTED and nothing is
     computed;
  2. supported range: the length limits and the ranges of the UNRESOLVED column of contract section 4;
  3. only then the numerals are converted and the quantity is recomputed (`_compute`).
"""
import copy
import hashlib
import json

from . import CERT_FORMAT, VERDICT_FORMAT, __version__, kernels, phase
from . import rational as R

PRODUCER = f"oscint-cert {__version__}"

# Assumptions are identified by key; their text lives here, never in a certificate.
ASSUMPTIONS = {
    "bessel-identification": "I(t, n) = 2 pi i^n J_n(t) for the lattice kernel (DLMF 10.9.2): proved on paper (L3), "
                             "validated numerically (L2), not machine-checked",
    "single-site-datum": "the initial datum is the unit vector at site 0 of the infinite lattice Z",
    "unit-l1-datum": "the bound is for a datum of l^1 norm 1 on the infinite lattice Z^d; a device is finite",
    "amplitude-one": "the bound is for the amplitude 1 on [a, b] (ampNorm = 1) and the phase t*omega(k) + xi*k, any xi",
}

# kind -> (statement label or None, assumption keys)
KINDS = {
    "bessel-j": (None, []),
    "lattice-population": ("LS-K", ["bessel-identification", "single-site-datum"]),
    "lattice-envelope": ("LS-D", ["unit-l1-datum"]),
    "vdc-hypothesis": ("S1.k", ["amplitude-one"]),
}
TOP_KEYS = {"format", "kind", "statement", "inputs", "claim", "assumptions", "producer"}


def kinds_table():
    """The kinds, their statements and their assumptions with the checker's text (the output of `kinds`)."""
    return {k: {"statement": lab, "assumptions": [{"key": x, "text": ASSUMPTIONS[x]} for x in asm]}
            for k, (lab, asm) in sorted(KINDS.items())}


class CertError(ValueError):
    pass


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


def loads_strict(text):
    """JSON with duplicate keys, NaN and Infinity refused (contract section 3). Used for the statement list."""
    return json.loads(text, object_pairs_hook=_no_duplicates, parse_constant=_no_constants)


def loads_certificate(text):
    """`loads_strict`, and in addition: a JSON float becomes a `JsonFloat` and an integer of more than 300 digits an
    `OversizeInt`, both refused by the checks in their context; no number token is converted unless it is an
    integer of at most 300 digits (so the interpreter's limit on integer-string conversion never decides)."""
    return json.loads(text, object_pairs_hook=_no_duplicates, parse_constant=_no_constants,
                      parse_int=_parse_int, parse_float=JsonFloat)


def parse_statements(raw):
    """The statement list from its bytes, as {label: entry}, and the SHA-256 of the bytes. Any defect is a
    CertError."""
    try:
        data = loads_strict(raw.decode("utf-8"))
        if not isinstance(data, dict) or data.get("format") != "oscint-statements 1":
            raise CertError("unknown statement-list format")
        out = {}
        for s in data["statements"]:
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
    """The statement list as {label: entry} and the SHA-256 of the file's bytes. Any defect is a CertError; an
    unreadable file is an OSError."""
    with open(path, "rb") as f:
        raw = f.read()
    return parse_statements(raw)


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
    # None (undecided) only for a fraction longer than 4000 characters, which phase 2 reports as UNRESOLVED
    if R.compare_numerals(obj["lo"], obj["hi"]) == 1:
        return f"{name}: lo exceeds hi"
    return None


_INPUT_KEYS = {
    "bessel-j": ("n", "x"),
    "lattice-population": ("n", "t"),
    "lattice-envelope": ("d", "t"),
    "vdc-hypothesis": ("phase", "order", "a", "b", "mu", "t"),
}


def _inputs_finding(kind, inputs):
    """Contract section 4, the REJECTED column, for the inputs of a known kind."""
    if not isinstance(inputs, dict):
        return "inputs: an object is required"
    keys = _INPUT_KEYS[kind]
    if set(inputs) != set(keys):
        return f"{kind} inputs: exactly {', '.join(keys)}"
    if kind in ("bessel-j", "lattice-population"):
        return _int_finding(inputs["n"], "n") or _num_finding(inputs[keys[1]], keys[1])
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
    # compare_numerals is None (undecided) only for a fraction longer than 4000 characters: UNRESOLVED in phase 2
    if R.compare_numerals(inputs["a"], inputs["b"]) == 1 or R.numeral_sign(inputs["mu"]) <= 0 or \
            R.numeral_sign(inputs["t"]) <= 0:
        return "vdc-hypothesis: need a <= b, mu > 0, t > 0"
    return phase.phase_error(inputs["phase"])


def _claim_box(kind, claim):
    return (claim["bound"], "claim.bound") if kind == "vdc-hypothesis" else (claim, "claim")


def _claim_finding(kind, claim):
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
    if "format" in cert and cert["format"] != CERT_FORMAT:
        note(f"format must be {CERT_FORMAT!r}")
    if "producer" in cert and not isinstance(cert["producer"], str):
        note("producer must be a string")
    kind = cert.get("kind")
    if not isinstance(kind, str) or kind not in KINDS:
        note(f"unknown kind {R.show(kind)}")
        return found
    label, assumptions = KINDS[kind]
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
    if kind in ("bessel-j", "lattice-population"):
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
    box, name = _claim_box(kind, claim)
    _length(box["lo"], name + ".lo", R.MAX_NUMERAL)
    _length(box["hi"], name + ".hi", R.MAX_NUMERAL)


# ---- phase 3: values and computation, for a certificate that passed phases 1 and 2. ----

def _values(kind, inputs):
    """The inputs as exact numbers (Fraction; integers stay int)."""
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
    f = _inputs_finding(kind, inputs)
    if f:
        raise CertError(f)
    _inputs_range(kind, inputs)
    stmt = None
    if label is not None:
        s = statements.get(label)
        if s is None:
            raise CertError(f"statement {label} is not in the statement list")
        stmt = {"label": label, "name": s["name"], "commitment": s["commitment"]}
    res = _compute(kind, _values(kind, inputs), digits)
    claim = dict(_enc(res["enclosure"], digits))
    if kind == "vdc-hypothesis":
        if res["hypothesis"] != "PASS":
            raise CertError(f"hypothesis not established: {res['hypothesis']} {json.dumps(res['detail'])}")
        claim = {"holds": True, "bound": _enc(res["enclosure"], digits)}
    return {"format": CERT_FORMAT, "kind": kind, "statement": stmt, "inputs": copy.deepcopy(inputs), "claim": claim,
            "assumptions": list(assumptions), "producer": PRODUCER}


def _verdict(status, cert, reasons, extra=None):
    kind = cert.get("kind") if isinstance(cert, dict) else None
    v = {"format": VERDICT_FORMAT, "status": status, "kind": kind if isinstance(kind, str) else None,
         "reasons": reasons, "checker": PRODUCER, "statements_sha256": None, "statement": None,
         "numeric_rung": None, "assumptions": None, "recomputed": None, "hypothesis": None,
         "certificate_sha256": None, "statements_pinned": False}
    v.update(extra or {})
    return v


def check(cert, statements, statements_sha256, digits=30):
    """The checker. Returns a verdict object whose status is CERTIFIED, REJECTED or UNRESOLVED."""
    if not isinstance(cert, dict):
        return _verdict("REJECTED", {}, ["certificate is not an object"], {"statements_sha256": statements_sha256})
    # phase 1: structure. Nothing below runs unless the whole certificate is well-formed.
    try:
        found = _structure(cert, statements)
    except (CertError, ValueError, KeyError, TypeError, RecursionError) as e:  # defensive: never CERTIFIED
        found = [str(e)]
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
    # phase 2: supported range. Nothing is compared, nothing is computed.
    try:
        _inputs_range(kind, cert["inputs"])
        _claim_range(kind, cert["claim"])
        box, name = _claim_box(kind, cert["claim"])
        claimed = (R.parse_rational(box["lo"]), R.parse_rational(box["hi"]))
        values = _values(kind, cert["inputs"])
    except R.Unresolved as e:
        return _verdict("UNRESOLVED", cert, [str(e)], extra)
    # phase 3: recompute, then the rules 3 to 6 of contract section 5.
    last = None
    for dg in (digits, 2 * digits):
        try:
            res = _compute(kind, values, dg)
            recomputed = _enc(res["enclosure"])
        except R.Unresolved as e:
            return _verdict("UNRESOLVED", cert, [str(e)], extra)
        except RecursionError:
            return _verdict("UNRESOLVED", cert, ["computation budget exceeded"], extra)
        except (ValueError, ArithmeticError) as e:  # the certificate is well-formed: a limit of the checker, not of it
            return _verdict("UNRESOLVED", cert, [f"the computation failed (a limit of the checker): {e}"], extra)
        if kind == "vdc-hypothesis":
            extra["hypothesis"] = {"status": res["hypothesis"], "detail": res["detail"]}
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


def check_bytes(raw, statements, statements_sha256, digits=30, pinned=False):
    """The checker on the bytes of a certificate: the one function behind both `python -m oscint_cert check` and
    `oscint_cert.api.verify_bytes`. Bytes that are not strict JSON in UTF-8 give REJECTED; `pinned` is recorded as
    `statements_pinned`, and `certificate_sha256` is the SHA-256 of `raw`."""
    try:
        cert = loads_certificate(raw.decode("utf-8"))
    except ValueError as e:  # JSONDecodeError, UnicodeDecodeError and CertError are ValueErrors
        v = _verdict("REJECTED", {}, [f"not strict JSON in UTF-8: {e}"], {"statements_sha256": statements_sha256})
    except RecursionError:  # a certificate is nested 4 deep at most
        v = _verdict("REJECTED", {}, ["JSON nested too deeply to be a certificate"],
                     {"statements_sha256": statements_sha256})
    else:
        v = check(cert, statements, statements_sha256, digits)
    v["statements_pinned"] = bool(pinned)
    v["certificate_sha256"] = hashlib.sha256(raw).hexdigest()
    return v
