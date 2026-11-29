# SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>
#
# SPDX-License-Identifier: Apache-2.0
"""A typed veneer over the checker (experimental, additive).

Every verdict comes from the internal `cert._check_bytes`, the same function behind `python -m oscint_cert check`
(and behind the public `cert.check_bytes`, which takes the statement list's bytes or a `PinnedRegistry`); a
`CheckResult` holds that verdict exactly as the command line prints it, and is made only by `verify_bytes` /
`verify_file`. No public function takes a statement mapping together with a hash or a pin flag from the caller. Nothing here can confer CERTIFIED by itself:
`make_certificate` is an untrusted producer, and only `verify_bytes` / `verify_file` report a status.

    registry = PinnedRegistry.from_file("stamps/statements.json", expected_sha256="<hex from the release notes>")
    result = verify_file("cert.json", registry)
    if result.status == "CERTIFIED": ...         # `if result:` raises TypeError on purpose

Exceptions: everything that the command line reports with exit code 3 raises an `OscIntError` (a `RegistryError`
for the statement list, a `UsageError` for a wrong argument, a `ProducerError` when `make_certificate` writes no
certificate, a `TransportError` when the input was not read completely or exceeds its byte limit). A certificate
with bad content is not an exception: it is a `CheckResult` with status REJECTED. A `TransportError` is never a
verdict (contract 0.2, section 5): bytes over the limit are refused before anything is parsed or hashed.
"""
from __future__ import annotations

import dataclasses
import hashlib
import json
import os
import types
from collections.abc import Mapping
from typing import Any, Literal

from . import cert as _C
from . import rational as _R

__all__ = ["OscIntError", "RegistryError", "UsageError", "ProducerError", "FloatInputError", "TransportError",
           "RegistryTransportError", "PinnedRegistry", "CheckResult", "Status", "verify_bytes", "verify_file",
           "make_certificate", "kinds", "CERT_LIMIT", "STATEMENTS_LIMIT"]

Status = Literal["CERTIFIED", "REJECTED", "UNRESOLVED"]
_EXIT = {"CERTIFIED": 0, "REJECTED": 1, "UNRESOLVED": 2}
CERT_LIMIT = _C.CERT_LIMIT              # 1 MiB
STATEMENTS_LIMIT = _C.STATEMENTS_LIMIT  # 8 MiB


class OscIntError(Exception):
    """A failure that the command line reports with exit code 3 and no verdict."""
    exit_code = 3


class RegistryError(OscIntError):
    """The statement list is unreadable, unusable, or does not have the expected SHA-256."""


class UsageError(OscIntError, ValueError):
    """A wrong argument (a precision outside 10 to 200, a str where bytes are required, a registry that was not
    made by `PinnedRegistry.from_bytes` / `from_file`, ...)."""


class ProducerError(OscIntError):
    """`make_certificate` writes no certificate (an input outside the tables of contract section 4, in either
    column, or a hypothesis that fails or is undecided)."""


class FloatInputError(ProducerError, TypeError):
    """A Python float among the inputs of `make_certificate`: numbers are exact rationals written as strings."""


class TransportError(OscIntError):
    """The input was not examined (contract 0.2, section 5): it is longer than its limit (a certificate 1 MiB, a
    statement list 8 MiB), or reading it failed (a missing file, a permission error, a directory, an I/O error).
    Distinct from every verdict: it is never turned into REJECTED or UNRESOLVED."""


class RegistryTransportError(TransportError, RegistryError):
    """A transport error on a statement list (also a `RegistryError`, as an unreadable list was before 0.3.0)."""


def _bytes(raw, what, limit):
    """`raw` as bytes, measured before any copy or parsing: more than `limit` bytes is a TransportError."""
    if isinstance(raw, (bytes, bytearray, memoryview)):
        n = raw.nbytes if isinstance(raw, memoryview) else len(raw)
        if n > limit:
            err = RegistryTransportError if what == "statement list" else TransportError
            raise err(f"the {what} is longer than {limit} bytes (transport limit); it was not examined")
        return bytes(raw)
    raise UsageError(f"{what}: bytes are required, not {type(raw).__name__} (encode text as UTF-8 first)")


def _digits(digits):
    if isinstance(digits, bool) or not isinstance(digits, int) or not 10 <= digits <= 200:
        raise UsageError("digits must be an integer between 10 and 200")
    return digits


def _deep_freeze(v):
    """A read-only copy: objects become mapping proxies, arrays tuples (the depth is at most 32)."""
    if isinstance(v, dict):
        return types.MappingProxyType({k: _deep_freeze(x) for k, x in v.items()})
    if isinstance(v, list):
        return tuple(_deep_freeze(x) for x in v)
    return v


# SHA-256 of a statement list's bytes -> its validated, frozen entries. A registry holds only its bytes and the
# expected hash; its entries are always the ones parsed from those bytes (see PinnedRegistry).
_PARSED: dict[str, Mapping[str, Mapping[str, Any]]] = {}
_PARSED_MAX = 8


def _parsed(raw: bytes):
    sha = hashlib.sha256(raw).hexdigest()
    st = _PARSED.get(sha)
    if st is None:
        statements, sha = _C.parse_statements(raw)  # TransportError or CertError
        st = types.MappingProxyType({k: _deep_freeze(v) for k, v in statements.items()})
        while len(_PARSED) >= _PARSED_MAX:
            _PARSED.pop(next(iter(_PARSED)))
        _PARSED[sha] = st
    return st, sha


def _registry_from_pickle(raw, expected_sha256):
    """Unpickling validates and hashes the bytes again, exactly as `from_bytes` does."""
    return PinnedRegistry.from_bytes(raw, expected_sha256)


class PinnedRegistry:
    """A statement list, validated exactly as the command line validates it, with the SHA-256 of its bytes
    (`sha256`, reported as `statements_sha256`) and whether that hash was required to have a given value (`pinned`,
    reported as `statements_pinned`).

    Instances are made only by `from_bytes` and `from_file`, which hash the bytes they parse. A registry holds
    nothing but those bytes and the expected hash; its entries and its `sha256` are derived from the bytes it holds,
    and the bytes are hashed again (and checked against the expected hash) at every use. What holds:
    - calling the class raises TypeError, and so do `dataclasses.replace`, `copy.replace` and subclassing;
    - assigning or deleting an attribute raises `dataclasses.FrozenInstanceError`; entries are read-only at every
      depth; `copy.copy` and `copy.deepcopy` return the same, immutable object;
    - unpickling re-parses and re-hashes the pickled bytes, by `from_bytes` on the pickled bytes and the pickled
      expected hash. A pickle is data the caller must trust like any other input: a pickle edited in the bytes only
      gives a RegistryError if it was pinned, or an unpinned registry whose hash is that of the edited bytes; a
      pickle edited in both the bytes and the stored expected hash gives a PINNED registry over the edited bytes,
      exactly as `from_bytes(edited_bytes, their_hash)` would. (Unpickling untrusted data is unsafe in Python in
      any case.)

    Trust boundary: Python has no access control. This guard stops accidental and ordinary misuse; it does not and
    cannot resist malicious code running in the same process. `object.__setattr__` and similar are in-process
    tampering, outside the boundary: for example `object.__setattr__(reg, "_expected", reg.sha256)` pins an unpinned
    registry, and replacing `_raw` changes the list (the hash reported is then that of the new bytes). Such code can
    equally rebind this module's functions, edit its private cache of parsed lists or replace the checker itself. A
    verdict is worth what the process that computed it is worth: run the checker in a process you control (the
    command line, pinned with `--expect-statements-sha256`, is the reference)."""
    __slots__ = ("_raw", "_expected")

    def __new__(cls, *args, **kwargs):
        raise TypeError("PinnedRegistry instances are made only by PinnedRegistry.from_bytes or .from_file")

    def __init_subclass__(cls, **kwargs):
        raise TypeError("PinnedRegistry cannot be subclassed")

    @classmethod
    def from_bytes(cls, raw: bytes, expected_sha256: str | None) -> PinnedRegistry:
        """Validate the statement list `raw`. With `expected_sha256` (hexadecimal, any letter case) the list must
        have that SHA-256 (`--expect-statements-sha256`); with None it is accepted unpinned. More than 8 MiB raises
        RegistryTransportError (before anything is parsed); any other defect raises RegistryError."""
        raw = _bytes(raw, "statement list", STATEMENTS_LIMIT)
        if expected_sha256 is not None and not isinstance(expected_sha256, str):
            raise UsageError("expected_sha256 must be a string or None")
        try:
            _st, sha = _parsed(raw)
        except _C.TransportError as e:
            raise RegistryTransportError(str(e)) from None
        except _C.CertError as e:
            raise RegistryError(str(e)) from None
        if expected_sha256 is not None and expected_sha256.lower() != sha:
            raise RegistryError(f"the statement list has SHA-256 {sha}, not the expected {expected_sha256}")
        self = object.__new__(PinnedRegistry)
        object.__setattr__(self, "_raw", raw)
        object.__setattr__(self, "_expected", None if expected_sha256 is None else sha)
        return self

    @classmethod
    def from_file(cls, path: str | os.PathLike[str], expected_sha256: str | None) -> PinnedRegistry:
        """`from_bytes` on the content of the file at `path`, of which at most 8 MiB + 1 bytes are read. An
        unreadable or longer file raises RegistryTransportError."""
        try:
            raw = _C.read_file_limited(path, STATEMENTS_LIMIT, "statement list")
        except _C.TransportError as e:
            raise RegistryTransportError(str(e)) from None
        return cls.from_bytes(raw, expected_sha256)

    def _state(self):
        """(entries, sha256, pinned), derived afresh from the bytes held. UsageError for an object that was not made
        by `from_bytes` / `from_file`, or whose bytes no longer have the hash it was pinned to."""
        try:
            raw, expected = self._raw, self._expected
        except AttributeError:
            raise UsageError("not a registry made by PinnedRegistry.from_bytes or .from_file") from None
        if type(raw) is not bytes or not (expected is None or isinstance(expected, str)):
            raise UsageError("not a registry made by PinnedRegistry.from_bytes or .from_file")
        try:
            st, sha = _parsed(raw)
        except (_C.TransportError, _C.CertError) as e:
            raise UsageError(f"the registry was altered: {e}") from None
        if expected is not None and expected != sha:
            raise UsageError("the registry was altered: its bytes no longer have the SHA-256 it was pinned to")
        return st, sha, expected is not None

    @property
    def sha256(self) -> str:
        """The SHA-256 (lower-case hexadecimal) of the statement list's bytes."""
        return self._state()[1]

    @property
    def pinned(self) -> bool:
        """True if the list was required to have a given SHA-256 and has it."""
        return self._state()[2]

    @property
    def labels(self) -> tuple[str, ...]:
        return tuple(self._state()[0])

    def entry(self, label: str) -> Mapping[str, Any]:
        """The statement list's entry for `label` (read-only, also nested values). KeyError if there is none."""
        return self._state()[0][label]

    def __setattr__(self, name, value):
        raise dataclasses.FrozenInstanceError(f"cannot assign to field {name!r}: a PinnedRegistry is immutable")

    def __delattr__(self, name):
        raise dataclasses.FrozenInstanceError(f"cannot delete field {name!r}: a PinnedRegistry is immutable")

    def __copy__(self):
        return self

    def __deepcopy__(self, memo):
        return self

    def __reduce__(self):
        return (_registry_from_pickle, (self._raw, self._expected))

    def __eq__(self, other):
        if not isinstance(other, PinnedRegistry):
            return NotImplemented
        return (self.sha256, self.pinned) == (other.sha256, other.pinned)

    def __hash__(self):
        return hash((self.sha256, self.pinned))

    def __repr__(self):
        try:
            return f"PinnedRegistry(sha256={self.sha256!r}, pinned={self.pinned!r})"
        except UsageError:
            return "PinnedRegistry(<not usable>)"


def _registry_state(registry):
    if type(registry) is not PinnedRegistry:
        raise UsageError("registry must be a PinnedRegistry")
    return registry._state()


class CheckResult:
    """A verdict of the checker, made only by `verify_bytes` and `verify_file`. It holds nothing but the verdict's
    text, `verdict_json`, exactly what `python -m oscint_cert check` prints for the same bytes, statement list, pin
    and precision; every other field (`status`, `reasons`, `certificate_sha256`, `statements_sha256`,
    `statements_pinned`, `verdict`, `exit_code`) is parsed from that text at every access, so no field can disagree
    with it. Calling the class, subclassing, `dataclasses.replace`, `copy.replace` and pickling raise TypeError;
    assigning or deleting an attribute raises `dataclasses.FrozenInstanceError`; `copy.copy` and `copy.deepcopy`
    return the same object. A verdict that leaves the process is text, and is worth what its source is worth; within
    the process the same trust boundary as for `PinnedRegistry` holds (`object.__setattr__` is outside it)."""
    __slots__ = ("_text",)

    def __new__(cls, *args, **kwargs):
        raise TypeError("CheckResult instances are made only by verify_bytes and verify_file")

    def __init_subclass__(cls, **kwargs):
        raise TypeError("CheckResult cannot be subclassed")

    def _v(self) -> dict[str, Any]:
        try:
            text = self._text
        except AttributeError:
            raise UsageError("not a CheckResult made by verify_bytes or verify_file") from None
        if type(text) is not str:
            raise UsageError("not a CheckResult made by verify_bytes or verify_file")
        return json.loads(text)

    @property
    def verdict_json(self) -> str:
        """The verdict exactly as the command line prints it (with the final newline)."""
        self._v()
        return self._text

    @property
    def verdict(self) -> dict[str, Any]:
        """The full verdict (contract section 5) as a new dict."""
        return self._v()

    @property
    def status(self) -> Status:
        return self._v()["status"]

    @property
    def reasons(self) -> tuple[str, ...]:
        return tuple(self._v()["reasons"])

    @property
    def certificate_sha256(self) -> str:
        return self._v()["certificate_sha256"]

    @property
    def statements_sha256(self) -> str:
        return self._v()["statements_sha256"]

    @property
    def statements_pinned(self) -> bool:
        return self._v()["statements_pinned"]

    @property
    def exit_code(self) -> int:
        """The exit code of `check` for this verdict: 0 CERTIFIED, 1 REJECTED, 2 UNRESOLVED."""
        return _EXIT[self.status]

    def __bool__(self):
        raise TypeError("a CheckResult has no truth value: compare result.status with 'CERTIFIED'")

    def __setattr__(self, name, value):
        raise dataclasses.FrozenInstanceError(f"cannot assign to field {name!r}: a CheckResult is immutable")

    def __delattr__(self, name):
        raise dataclasses.FrozenInstanceError(f"cannot delete field {name!r}: a CheckResult is immutable")

    def __copy__(self):
        return self

    def __deepcopy__(self, memo):
        return self

    def __reduce__(self):
        raise TypeError("a CheckResult cannot be pickled: keep verdict_json (text) and the certificate instead")

    def __repr__(self):
        try:
            return f"CheckResult(status={self.status!r}, certificate_sha256={self.certificate_sha256!r})"
        except UsageError:
            return "CheckResult(<not usable>)"


def _result(text: str) -> CheckResult:
    r = object.__new__(CheckResult)
    object.__setattr__(r, "_text", text)
    return r


def verify_bytes(raw: bytes, registry: PinnedRegistry, *, digits: int = 30) -> CheckResult:
    """Check the certificate whose bytes are `raw` against `registry`. Bad content is a REJECTED result, never an
    exception; more than 1 MiB raises TransportError before anything is parsed or hashed; a wrong argument raises
    UsageError."""
    raw = _bytes(raw, "certificate", CERT_LIMIT)
    statements, sha, pinned = _registry_state(registry)
    digits = _digits(digits)
    try:
        v = _C._check_bytes(raw, statements, sha, digits, pinned=pinned)  # sha and pin: derived from the bytes held
    except _C.TransportError as e:  # defensive: measured above already
        raise TransportError(str(e)) from None
    text = json.dumps(v, indent=1, sort_keys=True) + "\n"  # the command line's print() adds the newline
    return _result(text)


def verify_file(path: str | os.PathLike[str], registry: PinnedRegistry, *, digits: int = 30) -> CheckResult:
    """`verify_bytes` on the content of the file at `path` (also a pipe or a device), of which at most 1 MiB + 1
    bytes are read. An unreadable file, or one longer than 1 MiB, raises TransportError (exit code 3)."""
    _registry_state(registry)
    _digits(digits)
    try:
        raw = _C.read_file_limited(path, CERT_LIMIT, "certificate")
    except _C.TransportError as e:
        raise TransportError(str(e)) from None
    return verify_bytes(raw, registry, digits=digits)


def _reject_floats(inputs):
    stack, seen = [("inputs", inputs)], set()
    while stack:
        where, v = stack.pop()
        if isinstance(v, float):
            raise FloatInputError(f"{where}: a Python float ({v!r}) is not an exact number; write rationals as "
                                  f"strings such as \"7/2\" or \"0.25\", integers as int")
        if isinstance(v, (dict, list, tuple)) and id(v) not in seen:
            seen.add(id(v))
            items = v.items() if isinstance(v, dict) else enumerate(v)
            stack.extend((f"{where}[{k!r}]", x) for k, x in items)


def make_certificate(kind: str, inputs: Mapping[str, Any], registry: PinnedRegistry, *, digits: int = 30) -> bytes:
    """An UNTRUSTED producer: the bytes of a certificate for `kind` at `inputs`, exactly as `python -m oscint_cert
    make` writes them. The certificate proves nothing by being made; only `verify_bytes` / `verify_file` can find
    it CERTIFIED. Raises FloatInputError for a Python float among the inputs and ProducerError when no certificate
    can be written."""
    statements, _sha, _pinned = _registry_state(registry)
    digits = _digits(digits)
    _reject_floats(inputs)
    if isinstance(inputs, Mapping) and not isinstance(inputs, dict):
        inputs = dict(inputs)
    try:
        cert = _C.make(kind, inputs, statements, digits)
    except _R.Unresolved as e:
        raise ProducerError(f"no certificate: beyond the supported range or budget: {e}") from None
    except (ValueError, KeyError, TypeError, RecursionError) as e:  # CertError is a ValueError
        raise ProducerError(str(e)) from None
    return (json.dumps(cert, indent=1, sort_keys=True) + "\n").encode("utf-8")


def kinds() -> dict[str, dict[str, Any]]:
    """The certificate kinds, their statement labels and assumptions (the output of `python -m oscint_cert kinds`)."""
    return _C.kinds_table()
