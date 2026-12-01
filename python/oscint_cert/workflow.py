# SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>
#
# SPDX-License-Identifier: Apache-2.0
"""A workflow facade over the producer and the checker (EXPERIMENTAL; packet ADOPT, milestone M1, first slice).

Additive and not part of the checker's interface: it is not exported from `oscint_cert` (import it as
`oscint_cert.workflow`), changes no existing signature, and uses the standard library only. It may change or go away
until it is accepted. What it does, in order:

    exact model (oscint_cert.model) -> EntryRequest (prepare_entry) -> [untrusted planner: plan_entry]
      -> producer `api.make_certificate` (untrusted; writes bytes; must be a certificate of the request)
      -> checker on the IDENTICAL bytes (compared by SHA-256): `api.verify_bytes` in process, or the checker's
         command line in a worker process (`worker.check_in_worker`) whose raw verdict bytes become the result
      -> RunOutcome -> evidence capsule `oscint-run/1` (write_capsule, verify_capsule)

The only source of a status is the checker: `api.verify_bytes`, or the checker's own command line in a worker, whose
printed verdict is turned into a `CheckResult` by the checker's internal constructor after the facade has checked it
(format, certificate digest, trust inputs, exit code). This module never writes a status itself: a `Verdict` holds
that `CheckResult` and the raw bytes of the certificate and of the verdict; every other outcome (`TransportFailure`,
`WorkerLimit`, `ProducerFailure`, `NotRun`, `FacadeError`) has no status at all and means that no verdict was
obtained, never REJECTED or UNRESOLVED. No outcome, plan, request, binding, batch item, trust context or report has
a truth value (`bool()` raises TypeError).

Binding: every outcome carries a `RunBinding`, made only here (a module-private token; calling `RunBinding(...)` or
`Verdict(...)`, or `dataclasses.replace` on either, raises TypeError, and so does a subclass of `RunBinding` or of any
outcome type) and derived, never supplied: the request's digest from the request, the pins from the trust context,
and for a `Verdict` the format and acceptance digest from the `CheckResult` (a disagreement with the trust context
raises `WorkflowDefect`). A `Verdict` is bound to a request only if the certificate it is about parses (strictly, at
most 1 MiB) to the request's kind and producer inputs, in the format the trust context asks for.

Trust: a `TrustContext` is made only by the existing validated factories, `PinnedRegistry.from_bytes` with an expected
SHA-256 and optionally `PinnedAcceptance.from_bytes`; there is no network access, no digest map and no unpinned
registry. A capsule never certifies: a third party replays it with pins obtained independently (`verify_capsule`
takes a `TrustContext`, never the hashes recorded in the capsule). A verdict is conditional on the pinned statement
list, the kind's assumptions (the infinite lattice, the sign convention), and the correctness of the checker, which
is tested, not proved; it is not a validation of a physical model.

Trust boundary: as for `oscint_cert.api`, in-memory objects of a trusted application; code in the same process can
bypass every check here (`object.__setattr__`, passing the private token, rebinding functions), and nothing here
claims otherwise.
"""
from __future__ import annotations

import dataclasses
import errno
import hashlib
import json
import math
import os
import platform
import re
import stat
import sys
import tempfile
import time
from dataclasses import InitVar, dataclass
from fractions import Fraction
from typing import ClassVar

from . import CERT_FORMAT, CERT_FORMAT_03, VERDICT_FORMAT, VERDICT_FORMAT_03, __version__
from . import api as _api
from . import cert as _C
from . import hop as _H
from .model import (MAX_HOPS, Boundary, ExactRational, Infinite, InfiniteStencil, ModelError, Site,
                    SIGN_CHECKER, SIGN_NEGATED_PHYSICAL, domain_of, from_physical_hamiltonian)

__all__ = ["ALGORITHM_HOP_ENTRY", "ALGORITHM_LATTICE_ENVELOPE", "ALGORITHMS", "CAPSULE_FORMAT", "CAPSULE_FILES",
           "CAPSULE_LISTING_LIMIT", "EntryRequest", "prepare_entry", "TrustContext", "WorkerLimits", "RunBinding",
           "RunOutcome", "Verdict", "TransportFailure", "WorkerLimit", "ProducerFailure", "NotRun", "FacadeError",
           "OUTCOME_TAGS", "FACADE_ERROR_KINDS", "execute_entry", "execute_many", "BatchItem", "Plan",
           "NoFeasiblePlan", "plan_entry", "write_capsule", "verify_capsule", "CapsuleReport", "CapsuleError",
           "CapsuleWriteError", "WorkflowDefect", "PIN_EXPECTED_GIVEN", "PIN_LOCAL_SELF", "WORKER_MIN_MEMORY",
           "WORKER_MAX_MEMORY"]

# ---- algorithm tags: which producer route (certificate kind) a request asks for ----

ALGORITHM_HOP_ENTRY = "hop-entry/taylor"            # kind hop-entry (contract 0.2, section 8): gated in this build
ALGORITHM_LATTICE_ENVELOPE = "lattice-envelope/ls-d"  # kind lattice-envelope (statement LS-D), Laplacian model only
ALGORITHMS = {ALGORITHM_HOP_ENTRY: "hop-entry", ALGORITHM_LATTICE_ENVELOPE: "lattice-envelope"}

DEFAULT_UNITS = "time in the units of the coefficients (assumption sign-convention); no physical unit attached"
DIAGNOSTIC_LIMIT = 4096           # characters of a diagnostic kept in an outcome
UNIT_METADATA_LIMIT = 256
REQUEST_FORMAT = "oscint-request/1"
CAPSULE_FORMAT = "oscint-run/1"
CAPSULE_FILES = ("request.json", "certificate.json", "verdict.json", "run.json")
CAPSULE_LISTING_LIMIT = 16        # entries of a capsule directory that verify_capsule lists (it holds four files)
_CAPSULE_LIMITS = {"request.json": 1 << 20, "certificate.json": _api.CERT_LIMIT, "verdict.json": 16 << 20,
                   "run.json": 1 << 20}
CHECKER_NAME = "oscint_cert (Python)"
PIN_EXPECTED_GIVEN = "expected-hash-given"  # the caller gave the expected SHA-256 (from metadata it trusts)
PIN_LOCAL_SELF = "local-self-pin"           # hashed from the bytes themselves: byte identity only, not trust
PLAN_BITS = 1 << 16               # the planner's arithmetic budget (bits of the integers it compares)
WORKER_MIN_MEMORY = 1 << 20       # the smallest address-space limit of a worker that WorkerLimits accepts (1 MiB)
WORKER_MAX_MEMORY = (1 << 63) - 1  # the largest: from 2^63 on, setrlimit raises OverflowError (CPython 3.11, 3.12)
                                  # or, at 2^64 - 1 (CPython 3.13), sets RLIM_INFINITY, i.e. no limit at all
FACADE_ERROR_KINDS = ("defect", "os-error", "memory", "exception")
_HEX64 = re.compile(r"[0-9a-f]{64}")
_COMMIT = re.compile(r"[0-9a-f]{40}|[0-9a-f]{64}")
_TOKEN = object()                 # module-private: only this module makes a RunBinding or a Verdict
_CERTIFIED_EXIT = 0               # the checker's exit codes (contract 0.2, section 5): 0 for the status CERTIFIED,
_UNDECIDED_EXIT = 2               # 2 for UNRESOLVED
_CONTRACT_OF_VERDICT = {VERDICT_FORMAT: "0.2", VERDICT_FORMAT_03: "0.3"}
# the key sets of the checker's two verdict formats, taken from the checker's own verdict builders
_VERDICT_KEYS = {VERDICT_FORMAT: frozenset(_C._verdict_fields(VERDICT_FORMAT, "?", {}, [], None)),
                 VERDICT_FORMAT_03: frozenset(_C._Contract03(True, None, False).verdict("?", {}, []))}


class _Probe(Exception):
    pass


def _reason_prefix(fn):
    text = fn(_Probe())
    return text[:len(text) - len("_Probe: ")]


# the checker's reasons for an exception inside it (contract 0.2, section 4, erratum L-7), from its own functions
_INTERNAL_PREFIX = _reason_prefix(_C._internal)
_FAILED_PREFIX = _reason_prefix(_C._failed)

_clock = time.monotonic           # a module attribute, so that tests can drive the batch budgets deterministically


class CapsuleError(Exception):
    """A capsule could not be written (the directory exists, the outcome belongs to another request or trust
    context, its certificate is not one of the request) or is not a readable capsule directory. Never a verdict."""


class CapsuleWriteError(CapsuleError):
    """Writing a capsule failed after its directory was created (an OSError: disk full, a quota, a file descriptor
    limit, ...). `directory` names the partial directory, which is left in place, not deleted: it has no run.json,
    so `verify_capsule` reports it as incomplete."""

    def __init__(self, directory, message):
        super().__init__(message)
        self.directory = directory


class WorkflowDefect(RuntimeError):
    """An invariant of the facade failed: the checker's verdict is about other bytes than the producer wrote, the
    producer's bytes are not a certificate of the request, the worker's output is not the checker's verdict format,
    or a verdict disagrees with the trust context. A defect to report, never a verdict."""


def _sha(b: bytes) -> str:
    return hashlib.sha256(b).hexdigest()


def _bounded(text) -> str:
    text = str(text)
    return text if len(text) <= DIAGNOSTIC_LIMIT else text[:DIAGNOSTIC_LIMIT - 1] + "…"


def _clip(text, n=200) -> str:
    text = str(text)
    return text if len(text) <= n else text[:n - 1] + "…"


def _show(v) -> str:
    """A short, truncated repr of a value read from a capsule (never the raw value itself)."""
    if isinstance(v, str):
        return repr(v[:72]) + ("…" if len(v) > 72 else "")
    if type(v) is int:
        return repr(v) if v.bit_length() < 200 else f"<an integer of {v.bit_length()} bits>"
    if v is None or type(v) is bool:
        return repr(v)
    if isinstance(v, (dict, list, tuple)):
        return f"<a {type(v).__name__} of {len(v)} items>"
    return f"<a {type(v).__name__}>"


def _usage(msg):
    return _api.UsageError(msg)


def _is_int(v):
    return type(v) is int


def _no_truth(self):
    raise TypeError(f"{type(self).__name__} has no truth value: test its type or compare its fields")


# ---- the request ----

@dataclass(frozen=True)
class EntryRequest:
    """One exact request: the model, the boundary, the source and target sites, the time, the degree, the digits and
    the algorithm tag. `tolerance` is a goal for the untrusted planner only; it is never given to the producer or the
    checker and is never a hypothesis of a verdict. Validated at construction (also by `dataclasses.replace`).

    Algorithms:
    - `ALGORITHM_HOP_ENTRY` ("hop-entry/taylor"): the kind `hop-entry` at (model, t, degree N, source, target,
      digits); `digits` is the kind's input (1 to 100). Gated in this build: the checker answers UNRESOLVED where it
      would otherwise certify.
    - `ALGORITHM_LATTICE_ENVELOPE` ("lattice-envelope/ls-d"): the kind `lattice-envelope`, the bound of statement
      LS-D on |u(t, x)| at every site x for u(0) = the unit vector at `source` (l1 norm 1). Only for a model whose
      operator is the lattice Laplacian of LS-D (`InfiniteStencil.is_lattice_laplacian`); `degree` must be None (the
      bound has none); `digits` is the producer's and checker's working precision (10 to 200); the target does not
      enter the certificate (the bound holds at every site)."""
    algorithm: str
    model: InfiniteStencil
    boundary: Boundary
    source: Site
    target: Site
    time: ExactRational
    degree: int | None
    digits: int
    tolerance: ExactRational | None = None
    unit_metadata: str = DEFAULT_UNITS

    __bool__ = _no_truth

    def __post_init__(self):
        if type(self.algorithm) is not str or self.algorithm not in ALGORITHMS:
            raise ModelError(f"algorithm must be one of {sorted(ALGORITHMS)}, not {_show(self.algorithm)}")
        if type(self.model) is not InfiniteStencil:
            raise ModelError("model must be an InfiniteStencil (oscint_cert.model)")
        domain_of(self.boundary)  # UnsupportedBoundary for Periodic and OpenBox: before anything reaches the producer
        for name in ("source", "target"):
            s = getattr(self, name)
            if type(s) is not Site:
                raise ModelError(f"{name} must be a Site (use prepare_entry or Site.of)")
            if s.d != self.model.d:
                raise ModelError(f"{name} has {s.d} coordinates; the model has d = {self.model.d}")
        if type(self.time) is not ExactRational:
            raise ModelError("time must be an ExactRational (use prepare_entry or ExactRational.of)")
        if self.tolerance is not None and (type(self.tolerance) is not ExactRational or self.tolerance.numerator <= 0):
            raise ModelError("tolerance must be None or a positive ExactRational")
        u = self.unit_metadata
        if type(u) is not str or len(u) > UNIT_METADATA_LIMIT or not u.isprintable():
            raise ModelError(f"unit_metadata must be printable text of at most {UNIT_METADATA_LIMIT} characters")
        if self.algorithm == ALGORITHM_HOP_ENTRY:
            if not _is_int(self.degree) or not 0 <= self.degree <= _H.MAX_DEGREE:
                raise ModelError(f"degree: an int between 0 and {_H.MAX_DEGREE} is required for {self.algorithm}")
            if not _is_int(self.digits) or not 1 <= self.digits <= _H.MAX_DIGITS:
                raise ModelError(f"digits: an int between 1 and {_H.MAX_DIGITS} is required for {self.algorithm}")
        else:
            if self.degree is not None:
                raise ModelError(f"degree must be None for {self.algorithm} (the LS-D bound has no degree)")
            if not _is_int(self.digits) or not 10 <= self.digits <= 200:
                raise ModelError(f"digits: an int between 10 and 200 is required for {self.algorithm}")
            if not self.model.is_lattice_laplacian():
                raise ModelError(f"{self.algorithm}: the model's operator is not the lattice Laplacian of statement "
                                 "LS-D (h(+-e_j) = 1, h(0) = -2d, in the convention u' = iHu); LS-D says nothing "
                                 "about another model")

    @property
    def kind(self) -> str:
        return ALGORITHMS[self.algorithm]

    @property
    def check_digits(self) -> int:
        """The `digits` argument of `make_certificate` and `verify_bytes` (for hop-entry the API default 30, which
        the kind does not use: its precision is its own input `digits`)."""
        return 30 if self.algorithm == ALGORITHM_HOP_ENTRY else self.digits

    def producer_inputs(self) -> dict:
        """A fresh dict of built-in values: exactly the `inputs` given to `make_certificate`. No tolerance."""
        if self.algorithm == ALGORITHM_LATTICE_ENVELOPE:
            return {"d": self.model.d, "t": self.time.text}
        return {"d": self.model.d,
                "hops": [{"z": list(h.offset), "re": h.re.text, "im": h.im.text} for h in self.model.hops],
                "t": self.time.text, "degree": self.degree, "source": list(self.source.coords),
                "target": list(self.target.coords), "domain": domain_of(self.boundary), "digits": self.digits}

    def to_json_bytes(self) -> bytes:
        """The canonical description written as `request.json` (sorted keys, ASCII, final newline)."""
        obj = {"format": REQUEST_FORMAT, "algorithm": self.algorithm, "kind": self.kind,
               "model": self.model.to_json(), "boundary": domain_of(self.boundary),
               "source": list(self.source.coords), "target": list(self.target.coords), "time": self.time.text,
               "degree": self.degree, "digits": self.digits,
               "tolerance": None if self.tolerance is None else self.tolerance.text,
               "tolerance_role": "a goal of the untrusted planner only; never given to the producer or the checker",
               "unit_metadata": self.unit_metadata, "producer_inputs": self.producer_inputs()}
        return (json.dumps(obj, indent=1, sort_keys=True, ensure_ascii=True) + "\n").encode("ascii")

    def model_id(self) -> str:
        """"sha256:" and the SHA-256 of the model's canonical JSON (d, entries in order, sign)."""
        return "sha256:" + _sha(json.dumps(self.model.to_json(), sort_keys=True, separators=(",", ":"),
                                           ensure_ascii=True).encode("ascii"))


_REQUEST_KEYS = frozenset({"format", "algorithm", "kind", "model", "boundary", "source", "target", "time", "degree",
                           "digits", "tolerance", "tolerance_role", "unit_metadata", "producer_inputs"})


def _request_from_json(obj) -> EntryRequest:
    """The EntryRequest that a parsed request.json describes, rebuilt through the validating constructors
    (ModelError for anything they refuse). The caller compares `to_json_bytes()` of the result with the file's bytes,
    which also checks every derived field (kind, tolerance_role, producer_inputs) and the canonical form."""
    if type(obj) is not dict or set(obj) != _REQUEST_KEYS:
        raise ModelError(f"not an object with exactly the keys of {REQUEST_FORMAT}")
    if obj["format"] != REQUEST_FORMAT:
        raise ModelError(f"format {_show(obj['format'])} is not {REQUEST_FORMAT}")
    m = obj["model"]
    if type(m) is not dict or set(m) != {"d", "sign", "hops"} or type(m["hops"]) is not list:
        raise ModelError("model: an object with exactly d, sign and hops (a list) is required")
    if len(m["hops"]) > MAX_HOPS:
        raise ModelError(f"model: more than {MAX_HOPS} entries")
    entries = []
    for i, h in enumerate(m["hops"]):
        if type(h) is not dict or set(h) != {"z", "re", "im"}:
            raise ModelError(f"model.hops[{i}]: an object with exactly z, re and im is required")
        entries.append((h["z"], h["re"], h["im"]))
    if m["sign"] == SIGN_CHECKER:
        model = InfiniteStencil.of(m["d"], entries)
    elif m["sign"] == SIGN_NEGATED_PHYSICAL:  # h was -h_phys: the conversion applied again to -h gives h back
        model = from_physical_hamiltonian(m["d"], [(z, -ExactRational.of(re), -ExactRational.of(im))
                                                   for z, re, im in entries])
    else:
        raise ModelError(f"model.sign {_show(m['sign'])} is not a sign label of oscint_cert.model")
    if obj["boundary"] != {"type": "infinite"}:
        raise ModelError("boundary: only the infinite lattice can be requested")
    tol = obj["tolerance"]
    return EntryRequest(obj["algorithm"], model, Infinite(), Site.of(obj["source"], model.d),
                        Site.of(obj["target"], model.d), ExactRational.of(obj["time"]), obj["degree"], obj["digits"],
                        None if tol is None else ExactRational.of(tol), obj["unit_metadata"])


def prepare_entry(model, source, target, time, *, algorithm, degree, boundary, digits=30, tolerance=None,
                  unit_metadata=DEFAULT_UNITS) -> EntryRequest:
    """An `EntryRequest`, with `source` and `target` (lists or tuples of ints, or Sites), `time` and `tolerance`
    (as for `ExactRational.of`: a numeral string, an int or a Fraction; never a float) converted exactly. `algorithm`,
    `degree` and `boundary` have no default: the caller states them (a finite device is never silently treated as the
    infinite lattice). ModelError (UnsupportedBoundary for Periodic and OpenBox) for anything the model refuses."""
    if type(model) is not InfiniteStencil:
        raise ModelError("model must be an InfiniteStencil (oscint_cert.model)")
    domain_of(boundary)
    tol = None if tolerance is None else ExactRational.of(tolerance)
    return EntryRequest(algorithm, model, boundary, Site.of(source, model.d), Site.of(target, model.d),
                        ExactRational.of(time), degree, digits, tol, unit_metadata)


# ---- trust ----

class TrustContext:
    """The trust inputs of a run: a `PinnedRegistry` made by `PinnedRegistry.from_bytes(raw, expected_sha256)` and
    optionally a `PinnedAcceptance` made by `PinnedAcceptance.from_bytes`, with the raw bytes they were made from (a
    worker and a capsule need them). Made only by `from_bytes` (the expected SHA-256 from metadata the caller trusts)
    or `local_self_pin` (the bytes' own SHA-256: byte identity with these bytes, not trust; recorded as such). There
    is no unpinned registry and no way to pass a digest map. Immutable in the same sense as `PinnedRegistry`.

    A local self-pin cannot be told from a real pin by the checker's verdict: the registry is pinned to its own hash,
    so the verdict says `statements_pinned` true (and, with an acceptance, contract 0.3 rule 6 is met). The label
    "local-self-pin" is recorded only in a capsule's run.json (`pin_origin`, reported by `verify_capsule`)."""
    __slots__ = ("_registry", "_registry_raw", "_expected_registry", "_acceptance", "_acceptance_raw",
                 "_expected_acceptance", "_pin_origin")

    def __new__(cls, *args, **kwargs):
        raise TypeError("TrustContext instances are made only by TrustContext.from_bytes or .local_self_pin")

    def __init_subclass__(cls, **kwargs):
        raise TypeError("TrustContext cannot be subclassed")

    @classmethod
    def from_bytes(cls, registry_raw: bytes, expected_registry_sha256: str, *, acceptance_raw: bytes | None = None,
                   expected_acceptance_sha256: str | None = None) -> TrustContext:
        """`PinnedRegistry.from_bytes(registry_raw, expected_registry_sha256)` (RegistryError for a wrong hash) and,
        with both acceptance arguments, `PinnedAcceptance.from_bytes` against it. The expected SHA-256 is required."""
        return cls._make(registry_raw, expected_registry_sha256, acceptance_raw, expected_acceptance_sha256,
                         PIN_EXPECTED_GIVEN)

    @classmethod
    def local_self_pin(cls, registry_raw: bytes, *, acceptance_raw: bytes | None = None,
                       expected_acceptance_sha256: str | None = None) -> TrustContext:
        """A registry pinned to the SHA-256 of `registry_raw` itself: this shows byte identity with the bytes at hand
        and nothing about trust. Every capsule of such a context records `pin_origin` "local-self-pin"."""
        if not isinstance(registry_raw, (bytes, bytearray, memoryview)):
            raise _usage("registry_raw: bytes are required")
        n = registry_raw.nbytes if isinstance(registry_raw, memoryview) else len(registry_raw)
        if n > _api.STATEMENTS_LIMIT:
            raise _api.RegistryTransportError(f"the statement list is longer than {_api.STATEMENTS_LIMIT} bytes")
        return cls._make(registry_raw, _sha(bytes(registry_raw)), acceptance_raw, expected_acceptance_sha256,
                         PIN_LOCAL_SELF)

    @classmethod
    def _make(cls, registry_raw, expected, acceptance_raw, expected_acceptance, origin):
        if expected is None:
            raise _usage("an expected SHA-256 of the statement list is required: a TrustContext is always pinned")
        if not isinstance(expected, str):
            raise _usage("expected_registry_sha256 must be a string")
        reg = _api.PinnedRegistry.from_bytes(registry_raw, expected)  # measures before copying; RegistryError
        raw = bytes(registry_raw)
        if _sha(raw) != reg.sha256:  # a bytearray changed between the two reads
            raise _usage("registry_raw changed while it was being read")
        if (acceptance_raw is None) != (expected_acceptance is None):
            raise _usage("acceptance_raw and expected_acceptance_sha256 are given both or neither")
        acc = acc_raw = None
        if acceptance_raw is not None:
            acc = _api.PinnedAcceptance.from_bytes(acceptance_raw, expected_acceptance, reg)  # AcceptanceError
            acc_raw = bytes(acceptance_raw)
            if _sha(acc_raw) != acc.sha256:
                raise _usage("acceptance_raw changed while it was being read")
        self = object.__new__(cls)
        for k, v in (("_registry", reg), ("_registry_raw", raw), ("_expected_registry", expected.lower()),
                     ("_acceptance", acc), ("_acceptance_raw", acc_raw),
                     ("_expected_acceptance", None if acc is None else expected_acceptance.lower()),
                     ("_pin_origin", origin)):
            object.__setattr__(self, k, v)
        return self

    registry = property(lambda self: self._registry, doc="The PinnedRegistry (pinned).")
    acceptance = property(lambda self: self._acceptance, doc="The PinnedAcceptance, or None.")
    registry_bytes = property(lambda self: self._registry_raw, doc="The statement list's raw bytes.")
    acceptance_bytes = property(lambda self: self._acceptance_raw, doc="The manifest's raw bytes, or None.")
    expected_registry_sha256 = property(lambda self: self._expected_registry)
    expected_acceptance_sha256 = property(lambda self: self._expected_acceptance)
    pin_origin = property(lambda self: self._pin_origin, doc='"expected-hash-given" or "local-self-pin".')

    @property
    def registry_sha256(self) -> str:
        return self._registry.sha256

    @property
    def acceptance_sha256(self) -> str | None:
        return None if self._acceptance is None else self._acceptance.sha256

    @property
    def contract(self) -> str:
        """The certificate format this context asks of the producer and expects of the checker's verdict: "0.3" with
        an acceptance, else "0.2"."""
        return "0.3" if self._acceptance is not None else "0.2"

    __bool__ = _no_truth

    def __setattr__(self, name, value):
        raise dataclasses.FrozenInstanceError(f"cannot assign to field {name!r}: a TrustContext is immutable")

    def __delattr__(self, name):
        raise dataclasses.FrozenInstanceError(f"cannot delete field {name!r}: a TrustContext is immutable")

    def __copy__(self):
        return self

    def __deepcopy__(self, memo):
        return self

    def __reduce__(self):
        raise TypeError("a TrustContext cannot be pickled: keep the raw bytes and the expected SHA-256 values")

    def __repr__(self):
        return (f"TrustContext(registry_sha256={self.registry_sha256!r}, acceptance_sha256={self.acceptance_sha256!r}"
                f", pin_origin={self._pin_origin!r})")


def _require_trust(trust):
    if type(trust) is not TrustContext:
        raise _usage("trust must be a TrustContext (TrustContext.from_bytes or .local_self_pin)")
    return trust


def _certificate_format(req, trust):
    """The `format` the producer writes for `req` under `trust` (as `cert.make` chooses it)."""
    return CERT_FORMAT_03 if trust.contract == "0.3" else _C.FORMAT_REQUIRED.get(req.kind, CERT_FORMAT)


def _certificate_problem(raw, req, trust):
    """None if the bytes `raw` are a certificate of `req` under `trust`: at most 1 MiB, strict JSON (as the checker
    reads it), an object whose `kind` is the request's kind, whose `inputs` are exactly the request's producer inputs
    (compared as canonical JSON, so `true` is not `1`), and whose `format` is the one the trust context asks for.
    Else the reason (a short text; no raw value)."""
    if type(raw) is not bytes:
        return "the certificate is not bytes"
    if len(raw) > _api.CERT_LIMIT:
        return f"it is longer than {_api.CERT_LIMIT} bytes"
    try:
        cert = _C.loads_certificate(raw.decode("utf-8"))
    except (ValueError, RecursionError) as e:  # CertError, JSONDecodeError and UnicodeDecodeError are ValueErrors
        return f"it is not strict JSON ({_clip(e, 120)})"
    if type(cert) is not dict:
        return "it is not a JSON object"
    if cert.get("kind") != req.kind:
        return f"its kind {_show(cert.get('kind'))} is not the request's ({req.kind})"
    try:
        same = json.dumps(cert.get("inputs"), sort_keys=True) == json.dumps(req.producer_inputs(), sort_keys=True)
    except (TypeError, ValueError):  # a JsonFloat or an OversizeInt: not the request's inputs
        same = False
    if not same:
        return "its inputs are not the request's producer inputs"
    want = _certificate_format(req, trust)
    if cert.get("format") != want:
        return f"its format {_show(cert.get('format'))} is not {want}, the format this trust context asks for"
    return None


# ---- outcomes ----

def _memory_ok(m):
    """Whether `m` is an address-space limit that WorkerLimits accepts (and the JSON form of one in run.json)."""
    return _is_int(m) and WORKER_MIN_MEMORY <= m <= WORKER_MAX_MEMORY


@dataclass(frozen=True)
class WorkerLimits:
    """Limits of the worker process that runs `check` (`worker.check_in_worker`, POSIX): a wall-clock deadline in
    seconds (also the CPU limit, rounded up) and an address-space limit in bytes, an int between `WORKER_MIN_MEMORY`
    (1 MiB) and `WORKER_MAX_MEMORY` (2^63 - 1; a larger value is refused, as it would not be a limit the child can
    set). A limit below what the interpreter needs to import the checker (about 40 to 48 MiB on CPython 3.12 and
    3.13 on Linux x86-64, observed) gives a `WorkerLimit` ("memory", or "crash" when the interpreter reports the
    failure as another exception), never a verdict."""
    timeout_s: float
    memory_bytes: int = 1 << 30

    def __post_init__(self):
        t = self.timeout_s
        if type(t) not in (int, float) or not math.isfinite(t) or t <= 0:
            raise _usage("WorkerLimits.timeout_s must be a finite positive number of seconds")
        if not _memory_ok(self.memory_bytes):
            raise _usage(f"WorkerLimits.memory_bytes must be an int between {WORKER_MIN_MEMORY} and "
                         f"{WORKER_MAX_MEMORY} (2^63 - 1)")

    def to_json(self) -> dict:
        return {"timeout_ms": math.ceil(self.timeout_s * 1000), "memory_bytes": self.memory_bytes}


@dataclass(frozen=True)
class RunBinding:
    """What an outcome was computed for: the request (SHA-256 of its `request.json`), the trust inputs (pins, pin
    origin, contract) and the check's precision. Made only by this module (a private token: `RunBinding(...)` and
    `dataclasses.replace` raise TypeError) and derived, never supplied: `request_sha256` and `check_digits` from the
    request, the pins and `pin_origin` from the trust context, and for a `Verdict` the contract (from the verdict's
    format) and `acceptance_sha256` from the `CheckResult`, which must agree with the trust context (else
    WorkflowDefect). `write_capsule` refuses an outcome whose binding is not that of the request and trust it is
    given. No truth value; not picklable; cannot be subclassed (TypeError)."""
    request_sha256: str
    registry_sha256: str
    expected_registry_sha256: str
    acceptance_sha256: str | None
    expected_acceptance_sha256: str | None
    pin_origin: str
    contract: str        # the certificate format asked of the producer and found in the verdict: "0.2", or "0.3"
    check_digits: int
    _token: InitVar[object] = None

    def __post_init__(self, _token):
        if _token is not _TOKEN:
            raise TypeError("a RunBinding is made only by oscint_cert.workflow (derived from the request, the trust "
                            "context and the checker's result), never supplied")
        for k in ("request_sha256", "registry_sha256", "expected_registry_sha256"):
            if type(getattr(self, k)) is not str or not _HEX64.fullmatch(getattr(self, k)):
                raise _usage(f"RunBinding.{k}: 64 lower-case hexadecimal characters")
        for k in ("acceptance_sha256", "expected_acceptance_sha256"):
            v = getattr(self, k)
            if v is not None and (type(v) is not str or not _HEX64.fullmatch(v)):
                raise _usage(f"RunBinding.{k}: None or 64 lower-case hexadecimal characters")
        if self.pin_origin not in (PIN_EXPECTED_GIVEN, PIN_LOCAL_SELF) or self.contract not in ("0.2", "0.3") or \
                not _is_int(self.check_digits):
            raise _usage("RunBinding: pin_origin, contract or check_digits out of range")

    def __init_subclass__(cls, **kwargs):
        raise TypeError("RunBinding cannot be subclassed: a binding is made only by oscint_cert.workflow")

    __bool__ = _no_truth

    def __copy__(self):
        return self

    def __deepcopy__(self, memo):
        return self

    def __reduce__(self):
        raise TypeError("a RunBinding cannot be pickled: it is derived by the facade, never stored")


def _binding(req: EntryRequest, trust: TrustContext, result: _api.CheckResult | None = None) -> RunBinding:
    """The binding of an outcome of `req` under `trust`; for a Verdict, derived from its `result` as well (its
    format, acceptance digest, statement list digest and pin must be those of `trust`, else WorkflowDefect)."""
    contract, acceptance = trust.contract, trust.acceptance_sha256
    if result is not None:
        v = result.verdict
        contract = _CONTRACT_OF_VERDICT.get(v.get("format"))
        acceptance = v.get("acceptance_sha256")
        if contract != trust.contract or acceptance != trust.acceptance_sha256 or \
                v.get("statements_sha256") != trust.registry_sha256 or v.get("statements_pinned") is not True or \
                (contract == "0.3" and v.get("acceptance_pinned") is not (trust.acceptance is not None)):
            raise WorkflowDefect("the checker's verdict disagrees with the trust context (its format, statement list, "
                                 "pin or acceptance manifest is not the context's)")
    return RunBinding(_sha(req.to_json_bytes()), trust.registry_sha256, trust.expected_registry_sha256, acceptance,
                      trust.expected_acceptance_sha256, trust.pin_origin, contract, req.check_digits, _token=_TOKEN)


_OUTCOMES_SEALED = False  # True once the six variants below are defined: no further subclass of an outcome type


@dataclass(frozen=True, kw_only=True)
class RunOutcome:
    """The result of one run: exactly one of `Verdict`, `TransportFailure`, `WorkerLimit`, `ProducerFailure`,
    `NotRun`, `FacadeError` (a disjoint tagged union; `tag` names the variant). Only `Verdict` has a `status`. No
    outcome has a truth value. No outcome type (this base or a variant) can be subclassed once this module is
    loaded (TypeError): the six variants are the only ones. `elapsed_ms` is the wall time observed with a monotonic
    clock in this process: an observation, not evidence."""
    tag: ClassVar[str] = ""
    binding: RunBinding
    elapsed_ms: int | None = None

    def __post_init__(self):
        if type(self) not in _OUTCOMES:
            raise TypeError("RunOutcome is abstract: its variants are Verdict, TransportFailure, WorkerLimit, "
                            "ProducerFailure, NotRun and FacadeError")
        if type(self.binding) is not RunBinding:
            raise _usage("binding must be a RunBinding")
        if self.elapsed_ms is not None and (not _is_int(self.elapsed_ms) or self.elapsed_ms < 0):
            raise _usage("elapsed_ms must be None or a non-negative int")

    def __bool__(self):
        raise TypeError(f"a {type(self).__name__} has no truth value: test its type (or, for a Verdict, compare "
                        "its status)")

    def __init_subclass__(cls, **kwargs):  # inherited by every variant: also Verdict(...) cannot be subclassed
        if _OUTCOMES_SEALED:
            raise TypeError(f"{cls.__mro__[1].__name__} cannot be subclassed: the outcome variants are Verdict, "
                            "TransportFailure, WorkerLimit, ProducerFailure, NotRun and FacadeError, made by "
                            "oscint_cert.workflow")
        super().__init_subclass__(**kwargs)


def _check_diagnostic(text):
    if type(text) is not str or len(text) > DIAGNOSTIC_LIMIT:
        raise _usage(f"a diagnostic is a str of at most {DIAGNOSTIC_LIMIT} characters")


@dataclass(frozen=True, kw_only=True)
class Verdict(RunOutcome):
    """The checker's verdict: a `CheckResult` made by the checker (`api.verify_bytes`, or the checker's internal
    constructor on the raw verdict bytes that the worker's checker printed), the certificate's raw bytes and the
    verdict's raw bytes (exactly `result.verdict_json` in UTF-8). Made only by this module (a private token:
    `Verdict(...)` and `dataclasses.replace` raise TypeError). Construction checks that the certificate's SHA-256 is
    the verdict's `certificate_sha256`, that the verdict bytes are the result's text and that the binding is the
    result's (statement list, format, acceptance manifest). `route` "in-process": `verify_bytes` in this process;
    "worker": the checker's command line in a worker within `limits` (`verify_bytes` did not run in this process).
    Not picklable; cannot be subclassed (TypeError)."""
    tag: ClassVar[str] = "verdict"
    result: _api.CheckResult
    certificate: bytes
    verdict_bytes: bytes
    route: str
    limits: WorkerLimits | None = None
    _token: InitVar[object] = None

    def __post_init__(self, _token):
        if _token is not _TOKEN:
            raise TypeError("a Verdict is made only by oscint_cert.workflow (from the checker's own result on the "
                            "producer's bytes), never by its constructor")
        super().__post_init__()
        if type(self.result) is not _api.CheckResult:
            raise _usage("result must be a CheckResult made by the checker")
        if type(self.certificate) is not bytes or type(self.verdict_bytes) is not bytes:
            raise _usage("certificate and verdict_bytes must be bytes")
        if _sha(self.certificate) != self.result.certificate_sha256:
            raise _usage("the certificate bytes are not the bytes the verdict is about")
        if self.verdict_bytes != self.result.verdict_json.encode("utf-8"):
            raise _usage("verdict_bytes are not the verdict's text")
        v = self.result.verdict
        if v.get("statements_sha256") != self.binding.registry_sha256 or \
                _CONTRACT_OF_VERDICT.get(v.get("format")) != self.binding.contract or \
                v.get("acceptance_sha256") != self.binding.acceptance_sha256:
            raise _usage("the verdict's statement list, format or acceptance manifest is not the binding's")
        if (self.route, self.limits is None) not in (("in-process", True), ("worker", False)):
            raise _usage('route is "in-process" (no limits) or "worker" (with WorkerLimits)')
        if self.limits is not None and type(self.limits) is not WorkerLimits:
            raise _usage("limits must be WorkerLimits")

    @property
    def status(self):
        """The status of the checker's verdict, as the checker gave it."""
        return self.result.status

    @property
    def exit_code(self) -> int:
        return self.result.exit_code

    def __copy__(self):
        return self

    def __deepcopy__(self, memo):
        return self

    def __reduce__(self):
        raise TypeError("a Verdict cannot be pickled: keep its certificate and verdict bytes (a capsule)")


@dataclass(frozen=True, kw_only=True)
class TransportFailure(RunOutcome):
    """No verdict: the checker did not examine the certificate (contract 0.2, section 5; exit code 3), e.g. bytes
    over a limit, or a trust input refused in the worker (an exit 3 of the worker whose standard error names a
    MemoryError is a `WorkerLimit` "memory" instead). `certificate`: the bytes the producer wrote, if any."""
    tag: ClassVar[str] = "transport-failure"
    code: int = 3
    diagnostic: str
    certificate: bytes | None = None
    limits: WorkerLimits | None = None

    def __post_init__(self):
        super().__post_init__()
        if self.code != 3 or not _is_int(self.code):
            raise _usage("a transport failure has code 3")
        _check_diagnostic(self.diagnostic)
        if self.certificate is not None and type(self.certificate) is not bytes:
            raise _usage("certificate must be bytes or None")
        if self.limits is not None and type(self.limits) is not WorkerLimits:
            raise _usage("limits must be None or WorkerLimits")


@dataclass(frozen=True, kw_only=True)
class WorkerLimit(RunOutcome):
    """No verdict: the worker running `check` hit its deadline ("timeout"), ran out of memory ("memory": also a
    verdict of the worker's checker that reports a MemoryError, and an exit 3 whose standard error names one) or
    ended otherwise ("crash": also a verdict of the worker's checker that reports an internal failure). Distinct from
    UNRESOLVED: the certificate was not examined to the end within the limits."""
    tag: ClassVar[str] = "worker-limit"
    kind: str
    diagnostic: str
    exit_code: int | None
    certificate: bytes
    limits: WorkerLimits

    def __post_init__(self):
        super().__post_init__()
        if self.kind not in ("timeout", "memory", "crash"):
            raise _usage('WorkerLimit.kind is "timeout", "memory" or "crash"')
        _check_diagnostic(self.diagnostic)
        if self.exit_code is not None and not _is_int(self.exit_code):
            raise _usage("exit_code must be None or an int")
        if type(self.certificate) is not bytes or type(self.limits) is not WorkerLimits:
            raise _usage("certificate must be bytes and limits WorkerLimits")


@dataclass(frozen=True, kw_only=True)
class ProducerFailure(RunOutcome):
    """No certificate: `make_certificate` raised a `ProducerError` (an input in the REJECTED or UNRESOLVED column of
    the contract's tables, or beyond the producer's budget). `error` is the exception's type name."""
    tag: ClassVar[str] = "producer-failure"
    error: str
    diagnostic: str

    def __post_init__(self):
        super().__post_init__()
        if type(self.error) is not str or len(self.error) > 128:
            raise _usage("error must be a str of at most 128 characters")
        _check_diagnostic(self.diagnostic)


@dataclass(frozen=True, kw_only=True)
class NotRun(RunOutcome):
    """Not attempted: a batch budget was exhausted ("budget") or the batch was cancelled ("cancelled", also when
    `cancel()` raised: the exception is named in `detail`). Neither is a mathematical rejection of anything."""
    tag: ClassVar[str] = "not-run"
    reason: str
    detail: str

    def __post_init__(self):
        super().__post_init__()
        if self.reason not in ("budget", "cancelled"):
            raise _usage('NotRun.reason is "budget" or "cancelled"')
        _check_diagnostic(self.detail)


@dataclass(frozen=True, kw_only=True)
class FacadeError(RunOutcome):
    """No verdict: running the item raised an exception in this process, which `execute_many` recorded instead of
    losing the batch. `kind`: "defect" (a `WorkflowDefect`), "os-error" (an OSError, e.g. no file descriptor left),
    "memory" (a MemoryError in this process) or "exception" (any other Exception); `diagnostic`: the exception's type
    and message, bounded. Not a statement about the certificate or the model."""
    tag: ClassVar[str] = "facade-error"
    kind: str
    diagnostic: str

    def __post_init__(self):
        super().__post_init__()
        if self.kind not in FACADE_ERROR_KINDS:
            raise _usage(f"FacadeError.kind is one of {FACADE_ERROR_KINDS}")
        _check_diagnostic(self.diagnostic)


_OUTCOMES = (Verdict, TransportFailure, WorkerLimit, ProducerFailure, NotRun, FacadeError)
OUTCOME_TAGS = tuple(c.tag for c in _OUTCOMES)
_OUTCOMES_SEALED = True


# ---- execution ----

def _elapsed(t0):
    return max(0, int((_clock() - t0) * 1000))


def _verify(raw, trust, digits):
    acc = trust.acceptance
    return _api.verify_bytes(raw, trust.registry, digits=digits, acceptance=acc,
                             require_format=None if acc is None else "0.3")


def _same_bytes(result, sha):
    """The identical-bytes invariant, checked by SHA-256 (an explicit test, not an `assert`: it holds under -O)."""
    if result.certificate_sha256 != sha:
        raise WorkflowDefect(f"the checker's verdict is about the bytes with SHA-256 {result.certificate_sha256}, not "
                             f"the bytes the producer wrote ({sha})")


def _materialize(path, data):
    """Write `data` to a new file at `path` (mode 0600, never an existing file) for the worker."""
    fd = os.open(path, os.O_WRONLY | os.O_CREAT | os.O_EXCL | getattr(os, "O_CLOEXEC", 0), 0o600)
    with os.fdopen(fd, "wb") as f:
        f.write(data)
    return path


def _worker_verdict(data):
    """(text, verdict object) if `data`, the worker's standard output, is exactly a verdict as the checker prints it:
    at most `worker.STDOUT_CAP` bytes of ASCII, strict JSON (no duplicate key, no NaN, depth at most 32), an object
    with exactly the keys of its format (oscint-verdict/0.2 or /0.3, from the checker's own builders) and one of the
    checker's statuses, printed as `json.dumps(v, indent=1, sort_keys=True)` and a newline. Else WorkflowDefect."""
    from . import worker as _worker
    bad = WorkflowDefect("the worker's standard output is not a verdict in the checker's format")
    if type(data) is not bytes or len(data) > _worker.STDOUT_CAP:
        raise bad
    try:
        text = data.decode("ascii")
        if _C.depth_error(text) is not None:
            raise bad
        v = json.loads(text, object_pairs_hook=_C._no_duplicates, parse_constant=_C._no_constants)
    except (ValueError, RecursionError):
        raise bad from None
    if type(v) is not dict or v.get("format") not in _VERDICT_KEYS or set(v) != _VERDICT_KEYS[v["format"]] or \
            v.get("status") not in _api._EXIT or json.dumps(v, indent=1, sort_keys=True) + "\n" != text:
        raise bad
    return text, v


def _limit_failure(v):
    """"memory" or "crash" if the worker's verdict `v` reports an exception inside the checker (an internal failure,
    or a computation that could not be completed because of a MemoryError): under the worker's limits that is the
    limit, not a verdict on the certificate. Else None."""
    if _api._EXIT[v["status"]] != _UNDECIDED_EXIT or type(v.get("reasons")) is not list:
        return None
    for r in v["reasons"]:
        if type(r) is not str:
            continue
        if r.startswith(_INTERNAL_PREFIX):
            return "memory" if r[len(_INTERNAL_PREFIX):].startswith("MemoryError:") else "crash"
        if r.startswith(_FAILED_PREFIX) and r[len(_FAILED_PREFIX):].startswith("MemoryError:"):
            return "memory"
    return None


def _accepted_coherent(v):
    """Contract 0.3, sections 4 and 5, for a verdict of format 0.3 under the facade's trust context (which then has
    an acceptance manifest): `accepted` is null, true or false, and a verdict whose status has exit code 0 has
    `accepted` true (rule 7; both kinds the facade requests, lattice-envelope and hop-entry, are theorem-bearing)."""
    a = v.get("accepted")
    if a is not None and a is not True and a is not False:
        return False
    return _api._EXIT[v["status"]] != _CERTIFIED_EXIT or a is True


def _make_verdict(req, trust, res, raw, route, limits, t0):
    return Verdict(binding=_binding(req, trust, res), result=res, certificate=raw,
                   verdict_bytes=res.verdict_json.encode("utf-8"), route=route, limits=limits,
                   elapsed_ms=_elapsed(t0), _token=_TOKEN)


def _check_bound(raw, trust, req, limits, t0):
    """The checker on the bytes `raw`, already established as a certificate of `req` under `trust` (see `_check`),
    in process or, with `limits`, in a worker, as a RunOutcome."""
    sha = _sha(raw)
    binding = _binding(req, trust)
    if limits is None:
        try:
            res = _verify(raw, trust, req.check_digits)
        except _api.TransportError as e:  # also AcceptanceError: no verdict
            return TransportFailure(binding=binding, diagnostic=_bounded(e), certificate=raw, elapsed_ms=_elapsed(t0))
        _same_bytes(res, sha)
        return _make_verdict(req, trust, res, raw, "in-process", None, t0)
    from . import worker as _worker  # POSIX only; imported here so that the rest works everywhere
    d = tempfile.mkdtemp(prefix="oscint-run-")
    names = ("certificate.json", "statements.json", "acceptance.json")
    try:
        cert_path = _materialize(os.path.join(d, names[0]), raw)
        reg_path = _materialize(os.path.join(d, names[1]), trust.registry_bytes)
        args = ["--expect-statements-sha256", trust.expected_registry_sha256, "--digits", str(req.check_digits)]
        if trust.acceptance is not None:
            acc_path = _materialize(os.path.join(d, names[2]), trust.acceptance_bytes)
            args += ["--acceptance", acc_path, "--expect-acceptance-sha256", trust.expected_acceptance_sha256,
                     "--require-format", "0.3"]
        o = _worker.check_in_worker(cert_path, reg_path, extra_args=tuple(args), timeout_s=limits.timeout_s,
                                    memory_bytes=limits.memory_bytes)
    finally:  # by name: unlink and rmdir need no file descriptor (they work when none is left)
        for n in names:
            try:
                os.unlink(os.path.join(d, n))
            except OSError:  # FileNotFoundError for a file not made
                pass
        try:
            os.rmdir(d)
        except OSError:
            pass
    if o.kind == "verdict":
        text, v = _worker_verdict(o.stdout)
        if v.get("certificate_sha256") != sha:
            raise WorkflowDefect("the worker's verdict is not about the bytes the producer wrote")
        if _api._EXIT[v["status"]] != o.exit_code:
            raise WorkflowDefect("the worker's exit code is not the one of its verdict's status")
        kind = _limit_failure(v)
        if kind is not None:
            return WorkerLimit(binding=binding, kind=kind, exit_code=o.exit_code, certificate=raw, limits=limits,
                               diagnostic=_bounded("the worker's checker reported an exception under the limits: " +
                                                   "; ".join(str(r) for r in v["reasons"])), elapsed_ms=_elapsed(t0))
        if v.get("kind") != req.kind:
            raise WorkflowDefect("the worker's verdict is not about the request's kind")
        if v["format"] == VERDICT_FORMAT_03 and not _accepted_coherent(v):
            raise WorkflowDefect("the worker's verdict has an `accepted` that is not coherent with its status "
                                 "(contract 0.3, rule 7)")
        # the checker's own constructor on the checker's own printed verdict; verify_bytes does not run again here
        return _make_verdict(req, trust, _api._result(text), raw, "worker", limits, t0)
    if o.kind == "transport":
        return TransportFailure(binding=binding, diagnostic=_bounded(o.stderr), certificate=raw, limits=limits,
                                elapsed_ms=_elapsed(t0))
    if o.kind in ("timeout", "memory", "crash"):
        return WorkerLimit(binding=binding, kind=o.kind, diagnostic=_bounded(o.stderr), exit_code=o.exit_code,
                           certificate=raw, limits=limits, elapsed_ms=_elapsed(t0))
    raise WorkflowDefect(f"unknown worker outcome {o.kind!r}")


def _check(raw, trust, req, limits, t0):
    """The producer's bytes `raw` for `req`: unless they are over the transport limit (the checker then gives a
    TransportFailure), they must be a certificate of `req` under `trust` (else WorkflowDefect: the producer is this
    package's own and was given exactly the request's inputs), then `_check_bound`."""
    if len(raw) <= _api.CERT_LIMIT:
        why = _certificate_problem(raw, req, trust)
        if why is not None:
            raise WorkflowDefect(f"the producer's bytes are not a certificate of the request: {why}")
    return _check_bound(raw, trust, req, limits, t0)


def execute_entry(req: EntryRequest, trust: TrustContext, *, worker_limits: WorkerLimits | None = None) -> RunOutcome:
    """Build the exact inputs of `req`, call the producer `api.make_certificate` (format 0.3 when `trust` has an
    acceptance, else 0.2; the bytes must be a certificate of `req`, else WorkflowDefect), then the checker on the
    identical bytes (their SHA-256 must be the verdict's `certificate_sha256`, else WorkflowDefect).

    Without `worker_limits` the checker is `api.verify_bytes` in this process. With `worker_limits` (POSIX) it is the
    checker's command line in a worker process (`worker.check_in_worker`) on files holding exactly those bytes, and
    `verify_bytes` does not run in this process: the worker's printed verdict becomes the `CheckResult` (by the
    checker's internal constructor) once the facade has checked that it is in the checker's verdict format, is about
    these bytes, names the trust context's statement list, pin, acceptance manifest and format, and that the exit
    code is its status's (else WorkflowDefect). A worker verdict that reports an exception inside the checker (an
    internal failure, or a MemoryError) is a `WorkerLimit` ("memory" for a MemoryError, else "crash"), never a
    `Verdict`; any other worker verdict must also name the request's kind and, under contract 0.3, have an `accepted`
    coherent with its status (null, true or false; true for a status of exit code 0), else WorkflowDefect.
    "timeout", "memory" and "crash" of the worker are `WorkerLimit`s, exit code 3 a `TransportFailure` (or a
    `WorkerLimit` "memory" when the worker's standard error names a MemoryError: the checker reports some
    MemoryErrors as transport errors, e.g. while it chooses the verdict format under contract 0.3 pins).
    The deadline and the memory limit bound the worker only: the producer always runs in this process, under the
    checker's algorithmic budgets but with no deadline. A `ProducerError` becomes a `ProducerFailure`."""
    if type(req) is not EntryRequest:
        raise _usage("req must be an EntryRequest (prepare_entry)")
    _require_trust(trust)
    if worker_limits is not None and type(worker_limits) is not WorkerLimits:
        raise _usage("worker_limits must be None or WorkerLimits")
    t0 = _clock()
    try:
        raw = _api.make_certificate(req.kind, req.producer_inputs(), trust.registry, digits=req.check_digits,
                                    contract_version=trust.contract)
    except _api.ProducerError as e:
        return ProducerFailure(binding=_binding(req, trust), error=type(e).__name__, diagnostic=_bounded(e),
                               elapsed_ms=_elapsed(t0))
    return _check(raw, trust, req, worker_limits, t0)


@dataclass(frozen=True)
class BatchItem:
    """One item of `execute_many`: its index in the input, the request and its outcome. No truth value."""
    index: int
    request: EntryRequest
    outcome: RunOutcome

    __bool__ = _no_truth


def _seconds(v, name):
    if type(v) not in (int, float) or not math.isfinite(v) or v <= 0:
        raise _usage(f"{name} must be a finite positive number of seconds")
    return v


def _output_bytes(o):
    return len(getattr(o, "certificate", None) or b"") + len(getattr(o, "verdict_bytes", None) or b"")


def _describe(e):
    try:
        return _bounded(f"{type(e).__name__}: {e}")
    except Exception:  # noqa: BLE001 -- an exception whose str() fails: its type is still recorded
        return _bounded(type(e).__name__)


def _facade_error(req, trust, e, t0):
    kind = ("defect" if isinstance(e, WorkflowDefect) else "os-error" if isinstance(e, OSError) else
            "memory" if isinstance(e, MemoryError) else "exception")
    return FacadeError(binding=_binding(req, trust), kind=kind, diagnostic=_describe(e), elapsed_ms=_elapsed(t0))


def _cancelled(cancel, i):
    """None, or the (reason, detail) that stops the batch before item `i`: `cancel()` returned a truthy value, or
    raised (the exception is recorded), or returned a value whose truth cannot be tested."""
    try:
        c = cancel()
        if not c:
            return None
        return ("cancelled", f"cancelled before item {i}")
    except Exception as e:  # noqa: BLE001 -- a failing cancel hook cancels; the failure is recorded, not raised
        return ("cancelled", _bounded(f"cancelled before item {i}: cancel() raised {_describe(e)}"))


def execute_many(requests, trust: TrustContext, *, max_items: int, per_item_deadline: float, total_deadline: float,
                 total_output_cap: int, per_item_memory_bytes: int = 1 << 30, cancel=None) -> tuple[BatchItem, ...]:
    """`execute_entry` on each request in order, sequentially, every check in a worker (POSIX) with the deadline
    min(per_item_deadline, the time left of total_deadline) and `per_item_memory_bytes`. Returns one `BatchItem` per
    request, in input order with its index: no item is ever lost. Before each item the budgets are checked: once
    `max_items` items have run, the total deadline has passed, the certificate and verdict bytes produced so far
    reach `total_output_cap`, or `cancel()` returns a truthy value or raises, no further item is scheduled and every
    remaining one is a `NotRun` ("budget" or "cancelled"; neither is a rejection; an exception of `cancel()` is named
    in the detail). An exception raised while an item runs (an OSError such as no file descriptor left, a
    `WorkflowDefect`, any other Exception) becomes a `FacadeError` at that item's index, and the batch goes on;
    temporary files are removed in every case. BaseExceptions that are not Exceptions (KeyboardInterrupt,
    SystemExit) are not caught.

    What the deadlines bound: `per_item_deadline` is the worker's deadline (the check only); the producer runs in this
    process with no deadline, so an item can take longer than `per_item_deadline`, and `total_deadline` is checked
    between items only, so the batch can end later than `total_deadline` by one item's producer time and its worker
    deadline. The item that crosses the output cap is kept, so the output can exceed the cap by one item's bytes.
    `requests` (a list or tuple) is snapshotted and every element checked before anything runs. No process pool in
    this slice."""
    if type(requests) not in (list, tuple):
        raise _usage("requests must be a list or tuple of EntryRequest")
    reqs = tuple(requests)
    for i, r in enumerate(reqs):
        if type(r) is not EntryRequest:
            raise _usage(f"requests[{i}] is not an EntryRequest")
    _require_trust(trust)
    if not _is_int(max_items) or max_items < 0:
        raise _usage("max_items must be a non-negative int")
    if not _is_int(total_output_cap) or total_output_cap < 0:
        raise _usage("total_output_cap must be a non-negative int (bytes)")
    per_item_deadline = _seconds(per_item_deadline, "per_item_deadline")
    total_deadline = _seconds(total_deadline, "total_deadline")
    WorkerLimits(per_item_deadline, per_item_memory_bytes)  # validates the memory limit before anything runs
    if cancel is not None and not callable(cancel):
        raise _usage("cancel must be None or a callable (a truthy result cancels)")
    start = _clock()
    out, spent, stop = [], 0, None
    for i, r in enumerate(reqs):
        t_item = _clock()
        try:
            remaining = None
            if stop is None:
                remaining = total_deadline - (_clock() - start)
                if i >= max_items:
                    stop = ("budget", f"max_items ({max_items}) reached before item {i}")
                elif cancel is not None and (c := _cancelled(cancel, i)) is not None:
                    stop = c
                elif remaining <= 0:
                    stop = ("budget", f"total_deadline ({total_deadline} s) exhausted before item {i}")
                elif spent >= total_output_cap:
                    stop = ("budget", f"total_output_cap ({total_output_cap} bytes) reached before item {i}")
            if stop is not None:
                o = NotRun(binding=_binding(r, trust), reason=stop[0], detail=stop[1])
            else:
                limits = WorkerLimits(min(per_item_deadline, remaining), per_item_memory_bytes)
                o = execute_entry(r, trust, worker_limits=limits)
                spent += _output_bytes(o)
        except Exception as e:  # noqa: BLE001 -- recorded at its index: the batch never loses an item
            o = _facade_error(r, trust, e, t_item)
        out.append(BatchItem(i, r, o))
    return tuple(out)


# ---- the untrusted planner ----

@dataclass(frozen=True)
class Plan:
    """ADVICE ONLY (untrusted): the smallest degree N within the budget whose hop-entry radius
    r = (|t| M')^(N+1) / (N+1)! (contract 0.2, section 8; exact) is at most the tolerance. `request` is the input
    request with that degree. `in_envelope`: whether the planned request is in the conformance envelope of section 8
    item 4', inside which every conforming checker decides by exact arithmetic with no budget. The radius bounds the
    Taylor remainder of the re and im enclosures only (the claim is also rounded outward to `digits` places, and the
    amplitude enclosure adds 2*10^-digits); the checker knows nothing of the tolerance and decides independently."""
    request: EntryRequest
    degree: int
    radius: Fraction
    tolerance: ExactRational
    in_envelope: bool

    def __bool__(self):
        raise TypeError("a Plan has no truth value: test isinstance(plan, Plan)")


@dataclass(frozen=True)
class NoFeasiblePlan:
    """ADVICE ONLY: no degree within the budget meets the tolerance (or the algorithm has no degree, or the planner's
    arithmetic budget was reached). Not a statement about the model."""
    reason: str
    tolerance: ExactRational | None
    max_degree: int | None

    def __bool__(self):
        raise TypeError("a NoFeasiblePlan has no truth value: test isinstance(plan, Plan)")


def plan_entry(req: EntryRequest, tolerance=None, budget: int = _H.MAX_DEGREE) -> Plan | NoFeasiblePlan:
    """UNTRUSTED ADVICE. For `ALGORITHM_HOP_ENTRY`: the smallest degree N, 0 <= N <= `budget` (an int, at most 256),
    whose exact radius r(N) = (|t| M')^(N+1)/(N+1)! is at most `tolerance` (as for `ExactRational.of`, positive;
    None takes `req.tolerance`). Decided by exact integer comparison, incrementally, within `PLAN_BITS`; returns
    `NoFeasiblePlan` when no N within the budget qualifies, when the integers outgrow `PLAN_BITS`, or for an
    algorithm without a degree. Nothing here is a verdict; `execute_entry` neither reads nor needs a plan."""
    if type(req) is not EntryRequest:
        raise _usage("req must be an EntryRequest")
    tol = req.tolerance if tolerance is None else ExactRational.of(tolerance)
    if tol is None or tol.numerator <= 0:
        raise ModelError("a positive tolerance is required (argument or req.tolerance)")
    if not _is_int(budget) or not 0 <= budget <= _H.MAX_DEGREE:
        raise _usage(f"budget (the largest degree to consider) must be an int between 0 and {_H.MAX_DEGREE}")
    if req.algorithm != ALGORITHM_HOP_ENTRY:
        return NoFeasiblePlan(f"{req.algorithm} has no degree to plan (its bound is fixed by d and t)", tol, None)
    x = abs(req.time.to_fraction()) * req.model.m_prime()
    p, q = x.numerator, x.denominator
    tn, td = tol.numerator, tol.denominator
    big_p, big_q = p, q  # r(0) = x / 1!
    for n in range(budget + 1):
        if big_p * td <= tn * big_q:
            planned = dataclasses.replace(req, degree=n, tolerance=tol)
            values = {"hops": [(h.offset, h.re.to_fraction(), h.im.to_fraction()) for h in req.model.hops],
                      "t": req.time.to_fraction(), "degree": n, "source": req.source.coords}
            return Plan(planned, n, Fraction(big_p, big_q), tol, _H.in_envelope(values))
        if n == budget:
            break
        big_p, big_q = big_p * p, big_q * q * (n + 2)  # r(n + 1) = r(n) * x / (n + 2)
        if max(big_p.bit_length(), big_q.bit_length()) > PLAN_BITS:
            return NoFeasiblePlan(f"the planner's arithmetic budget ({PLAN_BITS} bits) was reached at degree "
                                  f"{n + 1} without meeting the tolerance", tol, budget)
    return NoFeasiblePlan(f"no degree between 0 and {budget} has a radius at most the tolerance", tol, budget)


# ---- the evidence capsule oscint-run/1 ----

def _json_bytes(obj) -> bytes:
    return (json.dumps(obj, indent=1, sort_keys=True, ensure_ascii=True) + "\n").encode("ascii")


_DIR_FLAGS = os.O_RDONLY | getattr(os, "O_DIRECTORY", 0) | getattr(os, "O_NOFOLLOW", 0) | getattr(os, "O_CLOEXEC", 0)


def _write_new(dfd, name, data):
    """A new regular file `name` in the directory `dfd` holding exactly `data` (never an existing file, never through
    a symbolic link), synced."""
    flags = os.O_WRONLY | os.O_CREAT | os.O_EXCL | getattr(os, "O_NOFOLLOW", 0) | getattr(os, "O_CLOEXEC", 0)
    fd = os.open(name, flags, 0o600, dir_fd=dfd)
    try:
        view = memoryview(data)
        while view:
            n = os.write(fd, view)
            view = view[n:]
        os.fsync(fd)
    finally:
        os.close(fd)


def _model_notes(req):
    sign = ("h = -h_phys, converted from i psi' = H_phys psi by from_physical_hamiltonian"
            if req.model.sign == SIGN_NEGATED_PHYSICAL else "coefficients as given: u' = iHu, (Hg)(x) = sum_z h(z) "
            "g(x - z)")
    return ["boundary: the infinite lattice Z^d (Infinite); a device is finite (modelling assumption)",
            f"sign: {sign}", f"units: {req.unit_metadata}"]


def _assumptions(req):
    return {"kind": list(_api.kinds()[req.kind]["assumptions"]), "model": _model_notes(req)}


_LABELS = {
    "elapsed_ms": "observed with a monotonic clock in the producing process; not evidence",
    "expected_registry_sha256": "the pin this run was given (see pin_origin); a replay obtains its pins "
                                "independently, never from this file",
    "expected_acceptance_sha256": "as expected_registry_sha256",
    "outcome": "what this run observed; a status, if any, is only in verdict.json, the checker's raw output",
    "capsule": "a capsule certifies nothing: verify_capsule re-runs the checker on certificate.json",
}
_DETAIL = {"verdict": lambda o: {"route": o.route},
           "transport-failure": lambda o: {"code": o.code, "diagnostic": o.diagnostic},
           "worker-limit": lambda o: {"kind": o.kind, "diagnostic": o.diagnostic},
           "producer-failure": lambda o: {"error": o.error, "diagnostic": o.diagnostic},
           "not-run": lambda o: {"reason": o.reason, "detail": o.detail},
           "facade-error": lambda o: {"kind": o.kind, "diagnostic": o.diagnostic}}


def _python_version():
    """The interpreter's version, never empty: `platform.python_version()`, or else the one of `sys.version_info`."""
    return platform.python_version() or "{}.{}.{}".format(*sys.version_info[:3])


def _python_implementation():
    """The interpreter's implementation, never empty: `platform.python_implementation()`, or else
    `sys.implementation.name`."""
    return platform.python_implementation() or sys.implementation.name


def _run_record(outcome, req, cert, verdict, source_commit):
    b = outcome.binding
    exit_code = {"verdict": lambda o: o.exit_code, "transport-failure": lambda o: o.code,
                 "worker-limit": lambda o: o.exit_code}.get(outcome.tag, lambda o: None)(outcome)
    limits = getattr(outcome, "limits", None)
    return {
        "format": CAPSULE_FORMAT,
        "model_id": req.model_id(),
        "request_sha256": b.request_sha256,
        "certificate_sha256": None if cert is None else _sha(cert),
        "verdict_sha256": None if verdict is None else _sha(verdict),
        "registry_sha256": b.registry_sha256,
        "expected_registry_sha256": b.expected_registry_sha256,
        "acceptance_sha256": b.acceptance_sha256,
        "expected_acceptance_sha256": b.expected_acceptance_sha256,
        "pin_origin": b.pin_origin,
        "checker_name": CHECKER_NAME,
        "checker_version": __version__,
        "contract": b.contract,
        "check": {"digits": b.check_digits, "require_format": "0.3" if b.contract == "0.3" else None},
        "exit_code": exit_code,
        "outcome": outcome.tag,
        "outcome_detail": _DETAIL[outcome.tag](outcome),
        "elapsed_ms": outcome.elapsed_ms,
        "assumptions": _assumptions(req),
        "unit_metadata": req.unit_metadata,
        "toolchain_or_release": {"python": _python_version(), "implementation": _python_implementation(),
                                 "oscint_cert": __version__, "source_commit": source_commit},
        "algorithm": req.algorithm,
        "limits": None if limits is None else limits.to_json(),
        "labels": dict(_LABELS),
    }


def write_capsule(directory, outcome: RunOutcome, request: EntryRequest, trust: TrustContext, *,
                  source_commit: str | None = None) -> str:
    """Write the evidence capsule `oscint-run/1` of `outcome` into the NEW directory `directory` (its parent must
    exist; an existing path, even an empty directory, raises CapsuleError: nothing is overwritten). Before anything is
    written: `outcome` must have been computed for `request` and `trust` (its binding, derived again here from the
    request, the trust context and, for a `Verdict`, its `CheckResult`, which must agree with the trust context);
    for a `Verdict`, the SHA-256 of its certificate must be its result's `certificate_sha256` and its verdict bytes
    its result's verdict text; and certificate bytes the outcome carries must be a certificate of `request` (at most
    1 MiB, strict JSON, the request's kind and producer inputs, the trust context's format), else CapsuleError.
    Files, in this order, each created exclusively, relative to the new directory opened without following a symbolic
    link, and synced: `request.json` (the request's canonical description), `certificate.json` (the producer's raw
    bytes, when there are any), `verdict.json` (the checker's raw bytes, for a `Verdict`), and last `run.json` (the
    record; a directory without it is incomplete). A failure after the directory was created raises
    `CapsuleWriteError`, which names the partial directory and leaves it in place. `source_commit`: None, or the 40-
    or 64-character lower-case hexadecimal commit of the source used. Returns the directory's path."""
    if type(outcome) not in _OUTCOMES:
        raise _usage("outcome must be a RunOutcome (Verdict, TransportFailure, WorkerLimit, ProducerFailure, NotRun, "
                     "FacadeError)")
    if type(request) is not EntryRequest:
        raise _usage("request must be an EntryRequest")
    _require_trust(trust)
    if source_commit is not None and (type(source_commit) is not str or not _COMMIT.fullmatch(source_commit)):
        raise _usage("source_commit must be None or 40 or 64 lower-case hexadecimal characters")
    result = None
    if type(outcome) is Verdict:  # re-checked here, also for an object that was not made by the facade's path
        result = getattr(outcome, "result", None)
        if type(result) is not _api.CheckResult:
            raise CapsuleError("the Verdict's result is not a CheckResult made by the checker")
        if type(getattr(outcome, "certificate", None)) is not bytes:
            raise CapsuleError("the Verdict's certificate is not bytes")
        if _sha(outcome.certificate) != result.certificate_sha256:
            raise CapsuleError("the Verdict's certificate is not the bytes its result is about (SHA-256)")
        if getattr(outcome, "verdict_bytes", None) != result.verdict_json.encode("utf-8"):
            raise CapsuleError("the Verdict's verdict bytes are not its result's verdict text")
    try:
        want = _binding(request, trust, result)  # for a Verdict, derived from its result as well
    except WorkflowDefect:
        raise CapsuleError("the Verdict's result disagrees with this trust context (its format, statement list, pin "
                           "or acceptance manifest)") from None
    if getattr(outcome, "binding", None) != want:
        raise CapsuleError("the outcome was not computed for this request and trust context (its binding differs)")
    cert = getattr(outcome, "certificate", None)
    if cert is not None:
        why = _certificate_problem(cert, request, trust)
        if why is not None:
            raise CapsuleError(f"the outcome's certificate is not a certificate of this request: {why}")
    path = os.fspath(directory)
    if type(path) is not str:
        raise _usage("directory must be a str path")
    parent = os.path.dirname(os.path.abspath(path))
    if not os.path.isdir(parent):
        raise CapsuleError(f"the parent directory of {path!r} does not exist")
    verdict = outcome.verdict_bytes if type(outcome) is Verdict else None
    files = [("request.json", request.to_json_bytes())]
    if cert is not None:
        files.append(("certificate.json", cert))
    if verdict is not None:
        files.append(("verdict.json", verdict))
    files.append(("run.json", _json_bytes(_run_record(outcome, request, cert, verdict, source_commit))))
    try:
        os.mkdir(path, 0o700)  # exclusive: an existing path is never reused
    except FileExistsError:
        raise CapsuleError(f"{path!r} exists: a capsule is written only into a new directory") from None
    except OSError as e:
        raise CapsuleError(f"cannot create {path!r}: {e.strerror or e}") from None
    try:
        dfd = os.open(path, _DIR_FLAGS)
        try:
            for name, data in files:
                _write_new(dfd, name, data)
            try:
                os.fsync(dfd)
            except OSError:
                pass
        finally:
            os.close(dfd)
    except OSError as e:
        raise CapsuleWriteError(path, f"writing the capsule failed ({type(e).__name__}: {e.strerror or e}); the "
                                      f"partial directory {path!r} is left in place, without run.json (incomplete)") \
            from e
    return path


@dataclass(frozen=True)
class CapsuleReport:
    """The result of `verify_capsule`. `problems`: empty exactly when the capsule is consistent. `replay`: the
    independent outcome of this replay, or None when the capsule has no certificate or its certificate is not bound
    to its request. `recorded_outcome` and `pin_origin`: the outcome tag and the pin origin that run.json records,
    only when the capsule is consistent (every check passed; else None); they are recorded claims checked for form
    (and the recorded outcome, where the replay can contradict it, against the replay: a recorded verdict must be
    the replayed one, and a recorded transport-failure must not replay in process to a verdict; a recorded
    worker-limit depends on the worker's resources and is checked for form only), not facts the capsule can prove.
    No truth value: read `consistent` or `problems`."""
    directory: str
    problems: tuple[str, ...]
    replay: RunOutcome | None
    recorded_outcome: str | None
    pin_origin: str | None = None

    @property
    def consistent(self) -> bool:
        return not self.problems

    def __bool__(self):
        raise TypeError("a CapsuleReport has no truth value: read report.consistent and report.problems")


_RUN_KEYS = ("format", "model_id", "request_sha256", "certificate_sha256", "verdict_sha256", "registry_sha256",
             "expected_registry_sha256", "acceptance_sha256", "expected_acceptance_sha256", "pin_origin",
             "checker_name", "checker_version", "contract", "check", "exit_code", "outcome", "outcome_detail",
             "elapsed_ms", "assumptions", "unit_metadata", "toolchain_or_release", "algorithm", "limits", "labels")
_DETAIL_KEYS = {"verdict": {"route"}, "transport-failure": {"code", "diagnostic"},
                "worker-limit": {"kind", "diagnostic"}, "producer-failure": {"error", "diagnostic"},
                "not-run": {"reason", "detail"}, "facade-error": {"kind", "diagnostic"}}
_DETAIL_VALUES = {("verdict", "route"): ("in-process", "worker"), ("transport-failure", "code"): (3,),
                  ("worker-limit", "kind"): ("timeout", "memory", "crash"),
                  ("not-run", "reason"): ("budget", "cancelled"), ("facade-error", "kind"): FACADE_ERROR_KINDS}


def _short_text(v, n):
    return type(v) is str and len(v) <= n and v.isprintable()


def _label_text(v):
    """A non-empty printable text of at most 64 characters (the interpreter's version and implementation)."""
    return _short_text(v, 64) and v != ""


def _run_problems(run, req, trust):
    """The problems of run.json (`run`, a parsed object of format oscint-run/1) against the rebuilt request `req` (or
    None if request.json is not a valid request) and the replayer's `trust`. Every message names the key; no raw value
    is interpolated except through `_show`."""
    p = []
    if set(run) != set(_RUN_KEYS):
        missing = sorted(set(_RUN_KEYS) - set(run))
        extra = [_show(k) for k in sorted(set(run) - set(_RUN_KEYS))[:8]]
        return [f"run.json does not have exactly the keys of {CAPSULE_FORMAT}: missing {missing}, unexpected {extra}"]
    tag = run["outcome"]
    if type(tag) is not str or tag not in OUTCOME_TAGS:
        p.append(f"run.json: outcome {_show(tag)} is not one of the facade's outcome tags {list(OUTCOME_TAGS)}")
        tag = None
    for k in ("request_sha256", "certificate_sha256", "verdict_sha256", "registry_sha256", "expected_registry_sha256",
              "acceptance_sha256", "expected_acceptance_sha256"):
        v = run[k]
        if not (v is None and k not in ("request_sha256", "registry_sha256", "expected_registry_sha256")) and \
                not (type(v) is str and _HEX64.fullmatch(v)):
            p.append(f"run.json: {k} {_show(v)} is not 64 lower-case hexadecimal characters" +
                     ("" if k in ("request_sha256", "registry_sha256", "expected_registry_sha256") else " or null"))
    if run["registry_sha256"] != trust.registry_sha256:
        p.append(f"the capsule records the statement list {_show(run['registry_sha256'])}; this replay pins "
                 f"{trust.registry_sha256}")
    if run["expected_registry_sha256"] != run["registry_sha256"]:
        p.append("run.json: expected_registry_sha256 is not registry_sha256 (a pin that did not match)")
    if run["acceptance_sha256"] != trust.acceptance_sha256:
        p.append(f"the capsule records the acceptance manifest {_show(run['acceptance_sha256'])}; this replay pins "
                 f"{trust.acceptance_sha256}")
    if run["expected_acceptance_sha256"] != run["acceptance_sha256"]:
        p.append("run.json: expected_acceptance_sha256 is not acceptance_sha256 (a pin that did not match)")
    if run["pin_origin"] not in (PIN_EXPECTED_GIVEN, PIN_LOCAL_SELF):
        p.append(f"run.json: pin_origin {_show(run['pin_origin'])} is not {PIN_EXPECTED_GIVEN} or {PIN_LOCAL_SELF}")
    if run["checker_name"] != CHECKER_NAME:
        p.append(f"run.json: checker_name {_show(run['checker_name'])} is not {CHECKER_NAME!r}")
    if not (_short_text(run["checker_version"], 64) and run["checker_version"]):
        p.append(f"run.json: checker_version {_show(run['checker_version'])} is not a short printable text")
    if run["contract"] != trust.contract:
        p.append(f"run.json: contract {_show(run['contract'])} is not {trust.contract}, the contract of this replay's "
                 "trust context")
    want_check = {"digits": None if req is None else req.check_digits,
                  "require_format": "0.3" if trust.contract == "0.3" else None}
    if req is not None and run["check"] != want_check:
        p.append(f"run.json: check {_show(run['check'])} is not {want_check}, derived from the request and this "
                 "replay's trust context")
    ec = run["exit_code"]
    if tag == "verdict":
        if ec not in (0, 1, 2) or type(ec) is not int:
            p.append(f"run.json: exit_code {_show(ec)} is not the exit code of a verdict (0, 1 or 2)")
    elif tag == "transport-failure":
        if ec != 3 or type(ec) is not int:
            p.append(f"run.json: exit_code {_show(ec)} is not 3 (a transport failure)")
    elif tag == "worker-limit":
        if ec is not None and type(ec) is not int:
            p.append(f"run.json: exit_code {_show(ec)} is not null or an int")
    elif tag is not None and ec is not None:
        p.append(f"run.json: exit_code {_show(ec)} is not null (the outcome {tag} has none)")
    cert, verdict = run["certificate_sha256"], run["verdict_sha256"]
    if tag == "verdict" and (cert is None or verdict is None):
        p.append("run.json records the outcome verdict without a certificate and a verdict")
    if tag is not None and tag != "verdict" and verdict is not None:
        p.append(f"run.json records the outcome {tag} with a verdict (only the outcome verdict has one)")
    if tag in ("producer-failure", "not-run", "facade-error") and cert is not None:
        p.append(f"run.json records the outcome {tag} with a certificate")
    if tag == "worker-limit" and cert is None:
        p.append("run.json records the outcome worker-limit without a certificate")
    detail = run["outcome_detail"]
    if tag is not None:
        if type(detail) is not dict or set(detail) != _DETAIL_KEYS[tag]:
            p.append(f"run.json: outcome_detail is not an object with exactly the keys {sorted(_DETAIL_KEYS[tag])} "
                     f"(outcome {tag})")
        else:
            for k, v in detail.items():
                allowed = _DETAIL_VALUES.get((tag, k))  # else a diagnostic: a str within the outcome's limit
                ok = (v in allowed and type(v) is type(allowed[0])) if allowed is not None else \
                    (type(v) is str and len(v) <= DIAGNOSTIC_LIMIT)
                if not ok:
                    p.append(f"run.json: outcome_detail.{k} {_show(v)} is not valid for the outcome {tag}")
    em = run["elapsed_ms"]
    if em is not None and (type(em) is not int or em < 0):
        p.append(f"run.json: elapsed_ms {_show(em)} is not null or a non-negative int")
    lim = run["limits"]
    if lim is not None and (type(lim) is not dict or set(lim) != {"timeout_ms", "memory_bytes"} or
                            type(lim["timeout_ms"]) is not int or lim["timeout_ms"] < 1 or
                            not _memory_ok(lim["memory_bytes"])):
        p.append(f"run.json: limits {_show(lim)} is not null or the JSON form of WorkerLimits (timeout_ms >= 1, "
                 f"memory_bytes between {WORKER_MIN_MEMORY} and {WORKER_MAX_MEMORY})")
    route = detail.get("route") if tag == "verdict" and type(detail) is dict else None
    if (tag == "worker-limit" or route == "worker") and lim is None:
        p.append("run.json records a worker run without limits")
    if (tag in ("producer-failure", "not-run", "facade-error") or route == "in-process") and lim is not None:
        p.append(f"run.json records limits for a run without a worker (outcome {tag})")
    tr = run["toolchain_or_release"]
    if type(tr) is not dict or set(tr) != {"python", "implementation", "oscint_cert", "source_commit"} or \
            not _label_text(tr["python"]) or not _label_text(tr["implementation"]) or \
            tr["oscint_cert"] != run["checker_version"] or \
            not (tr["source_commit"] is None or (type(tr["source_commit"]) is str and
                                                 _COMMIT.fullmatch(tr["source_commit"]))):
        p.append("run.json: toolchain_or_release is not an object with exactly python and implementation (each a "
                 "non-empty short printable text), oscint_cert (the checker_version) and source_commit (null or a "
                 "hexadecimal commit)")
    if run["labels"] != _LABELS:
        p.append("run.json: labels are not the facade's labels")
    if req is not None:
        for k, want in (("model_id", req.model_id()), ("algorithm", req.algorithm),
                        ("unit_metadata", req.unit_metadata), ("assumptions", _assumptions(req))):
            if run[k] != want:
                p.append(f"run.json: {k} {_show(run[k])} is not the one derived from request.json")
    return p


def _read_at(dfd, name, limit):
    """The bytes of the regular file `name` in the directory `dfd` (at most `limit`), or None if there is no entry of
    that name: a symbolic link, a FIFO, a device or a directory is refused without blocking (O_NOFOLLOW, O_NONBLOCK,
    then fstat), and so is a longer file (CapsuleError)."""
    flags = os.O_RDONLY | getattr(os, "O_NOFOLLOW", 0) | getattr(os, "O_NONBLOCK", 0) | getattr(os, "O_CLOEXEC", 0)
    try:
        fd = os.open(name, flags, dir_fd=dfd)
    except FileNotFoundError:
        return None
    except OSError as e:
        raise CapsuleError(f"{name}: cannot be opened as a regular file ({e.strerror})") from None
    try:
        if not stat.S_ISREG(os.fstat(fd).st_mode):
            raise CapsuleError(f"{name}: not a regular file")
        chunks, n = [], 0
        while n <= limit:
            b = os.read(fd, min(1 << 20, limit + 1 - n))
            if not b:
                break
            chunks.append(b)
            n += len(b)
        if n > limit:
            raise CapsuleError(f"{name}: longer than {limit} bytes (not examined)")
        return b"".join(chunks)
    except OSError as e:
        raise CapsuleError(f"{name}: cannot be read ({e.strerror})") from None
    finally:
        os.close(fd)


def _strict(data, name):
    """(object, None) for strict JSON in UTF-8 (duplicate keys, NaN, floats, more than 300 digits and depth over 32
    refused), else (None, problem)."""
    try:
        return _C.loads_strict(data.decode("utf-8")), None
    except (ValueError, RecursionError) as e:  # CertError, JSONDecodeError and UnicodeDecodeError are ValueErrors
        return None, f"{name} is not strict JSON: {_clip(e, 200)}"


def verify_capsule(directory, trust: TrustContext, *, worker_limits: WorkerLimits | None = None) -> CapsuleReport:
    """Replay the capsule in `directory` against `trust`, which the replayer builds from pins obtained independently
    (the hashes recorded in the capsule are compared with it, never used as pins). The directory is opened once
    (O_DIRECTORY | O_NOFOLLOW: a symbolic link is refused) and every listing and file is read relative to that
    descriptor, so a later swap of the path changes nothing; at most `CAPSULE_LISTING_LIMIT` (16) entries are listed,
    and more is one problem. Checks, each failure a named problem:
    - only the fixed file names; every file a regular file within its size limit;
    - run.json: strict JSON of format `oscint-run/1` with exactly its keys, each of its type; the outcome one of the
      facade's tags, with the files, exit code, details and limits that tag has; the SHA-256 of request.json,
      certificate.json and verdict.json equal to those recorded (a file is present exactly when its hash is
      recorded); the recorded statement list and acceptance (and the pins, which must equal them) those of `trust`;
      the contract and `check` those of `trust` and the request; `model_id`, `algorithm`, `unit_metadata` and
      `assumptions` those derived from request.json;
    - request.json: strict JSON, at most 1 MiB, that rebuilds through the validating constructors to an
      `EntryRequest` whose canonical serialisation is exactly the file's bytes;
    - certificate.json: a certificate of that request (strict JSON, its kind and producer inputs, the format of
      `trust`). Only then is the certificate replayed: the checker runs again (`verify_bytes`, or a worker with
      `worker_limits`) on the saved bytes with the request's `check_digits`, bound to that request, and when the
      capsule records a verdict the replay must be a verdict equal to verdict.json byte for byte, with the recorded
      exit code; when it records a transport-failure (which does not depend on resources) and the replay ran in
      process (no `worker_limits`) under the same pins as recorded, the replay must not be a verdict (a verdict
      contradicts the recorded outcome; a replay in a worker is not compared with it).
    The replay's own outcome is returned separately (`replay`). What run.json records that no replay determines
    (elapsed time, the limits, the toolchain, `pin_origin`, a worker-limit, which depends on the worker's resources
    and is never compared with the replay, and an outcome without a certificate) is checked for form and consistency
    only. Reads only; extracts no archive; executes nothing from the capsule. CapsuleError if
    `directory` cannot be opened as a directory."""
    _require_trust(trust)
    if worker_limits is not None and type(worker_limits) is not WorkerLimits:
        raise _usage("worker_limits must be None or WorkerLimits")
    path = os.fspath(directory)
    if type(path) is not str:
        raise _usage("directory must be a str path")
    try:
        dfd = os.open(path, _DIR_FLAGS)
    except OSError as e:
        why = "a symbolic link" if e.errno == errno.ELOOP or os.path.islink(path) else e.strerror
        raise CapsuleError(f"{path!r} cannot be opened as a directory ({why})") from None
    try:
        return _verify_at(path, dfd, trust, worker_limits)
    finally:
        os.close(dfd)


def _verify_at(path, dfd, trust, worker_limits):
    problems = []
    names, excess = [], False
    try:
        with os.scandir(dfd) as it:
            for entry in it:
                if len(names) == CAPSULE_LISTING_LIMIT:
                    excess = True
                    break
                names.append(entry.name)
    except OSError as e:
        problems.append(f"the directory cannot be listed ({e.strerror})")
    for n in sorted(set(names) - set(CAPSULE_FILES)):
        problems.append(f"unexpected entry {_show(n)}: a capsule holds only {', '.join(CAPSULE_FILES)}")
    if excess:
        problems.append(f"the directory holds more than {CAPSULE_LISTING_LIMIT} entries; it was not listed further "
                        "(a capsule holds four files)")
    files, present = {}, set()
    for n in CAPSULE_FILES:
        try:
            data = _read_at(dfd, n, _CAPSULE_LIMITS[n])
        except CapsuleError as e:
            present.add(n)
            problems.append(str(e))
            continue
        if data is not None:
            present.add(n)
            files[n] = data
    if "run.json" not in files:
        problems.append("run.json is missing or unreadable: the capsule is incomplete")
        return CapsuleReport(path, tuple(problems), None, None)
    run, why = _strict(files["run.json"], "run.json")
    if why is not None:
        problems.append(why)
        return CapsuleReport(path, tuple(problems), None, None)
    if type(run) is not dict or run.get("format") != CAPSULE_FORMAT:
        problems.append(f"run.json is not of format {CAPSULE_FORMAT}")
        return CapsuleReport(path, tuple(problems), None, None)
    req = None
    if "request.json" in files:
        obj, why = _strict(files["request.json"], "request.json")
        if why is not None:
            problems.append(why)
        else:
            try:
                req = _request_from_json(obj)
            except (ModelError, TypeError, ValueError) as e:
                problems.append(f"request.json does not describe a valid request: {_clip(e)}")
            else:
                if req.to_json_bytes() != files["request.json"]:
                    problems.append("request.json is not the canonical serialisation of the request it describes")
                    req = None
    run_problems = _run_problems(run, req, trust)
    problems += run_problems
    keys_ok = set(run) == set(_RUN_KEYS)
    for name, key in (("request.json", "request_sha256"), ("certificate.json", "certificate_sha256"),
                      ("verdict.json", "verdict_sha256")):
        want, data = run.get(key), files.get(name)
        if want is None:
            if name in present:
                problems.append(f"{name} is present, but run.json records no {key}")
            elif name == "request.json":
                problems.append("run.json records no request_sha256")
        elif name not in present:
            problems.append(f"{name} is missing (run.json records {key} {_show(want)})")
        elif data is not None and _sha(data) != want:
            problems.append(f"{name} has SHA-256 {_sha(data)}, run.json records {_show(want)}")
    cert = files.get("certificate.json")
    replay = None
    if cert is not None:
        why = "request.json is not a valid request" if req is None else _certificate_problem(cert, req, trust)
        if why is not None:
            problems.append(f"certificate.json is not bound to request.json: {why}; it was not replayed")
        else:
            replay = _check_bound(cert, trust, req, worker_limits, _clock())
            if keys_ok and run.get("verdict_sha256") is not None:
                if type(replay) is not Verdict:
                    problems.append(f"the replay gave no verdict ({replay.tag}); the capsule records one")
                else:
                    if "verdict.json" in files and replay.verdict_bytes != files["verdict.json"]:
                        problems.append("verdict.json differs from the replayed verdict (byte comparison)")
                    if run.get("outcome") == "verdict" and run.get("exit_code") != replay.exit_code:
                        problems.append(f"run.json: exit_code {_show(run.get('exit_code'))} is not the replayed "
                                        f"verdict's exit code ({replay.exit_code})")
            elif keys_ok and worker_limits is None and type(replay) is Verdict and \
                    run.get("outcome") == "transport-failure" and \
                    run.get("registry_sha256") == trust.registry_sha256 and \
                    run.get("acceptance_sha256") == trust.acceptance_sha256:
                # a transport failure does not depend on resources; a worker limit does, so a recorded worker-limit
                # is never compared with this unbounded replay (it stays a claim checked for form)
                problems.append("run.json records the outcome transport-failure (the checker did not examine the "
                                "certificate), but certificate.json replays in process, under the same pins, to a "
                                f"verdict (exit code {replay.exit_code}): the recorded outcome contradicts the replay")
    ok = not problems
    return CapsuleReport(path, tuple(problems), replay, run["outcome"] if ok else None,
                         run["pin_origin"] if ok else None)
