# SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>
#
# SPDX-License-Identifier: Apache-2.0
"""A typed veneer over the checker (experimental, additive).

Every verdict comes from `cert.check_bytes`, the same function behind `python -m oscint_cert check`; a
`CheckResult` holds that verdict exactly as the command line prints it. Nothing here can confer CERTIFIED by itself:
`make_certificate` is an untrusted producer, and only `verify_bytes` / `verify_file` report a status.

    registry = PinnedRegistry.from_file("stamps/statements.json", expected_sha256="<hex from the release notes>")
    result = verify_file("cert.json", registry)
    if result.status == "CERTIFIED": ...         # `if result:` raises TypeError on purpose

Exceptions: everything that the command line reports with exit code 3 raises an `OscIntError` (a `RegistryError`
for the statement list, a `UsageError` for a wrong argument or an unreadable certificate file, a `ProducerError`
when `make_certificate` writes no certificate). A certificate with bad content is not an exception: it is a
`CheckResult` with status REJECTED.
"""
from __future__ import annotations

import json
import os
import types
from collections.abc import Mapping
from dataclasses import dataclass, field
from typing import Any, Literal

from . import cert as _C
from . import rational as _R

__all__ = ["OscIntError", "RegistryError", "UsageError", "ProducerError", "FloatInputError", "PinnedRegistry",
           "CheckResult", "Status", "verify_bytes", "verify_file", "make_certificate", "kinds"]

Status = Literal["CERTIFIED", "REJECTED", "UNRESOLVED"]
_EXIT = {"CERTIFIED": 0, "REJECTED": 1, "UNRESOLVED": 2}


class OscIntError(Exception):
    """A failure that the command line reports with exit code 3 and no verdict."""
    exit_code = 3


class RegistryError(OscIntError):
    """The statement list is unreadable, unusable, or does not have the expected SHA-256."""


class UsageError(OscIntError, ValueError):
    """A wrong argument (a precision outside 10 to 200, a str where bytes are required, ...) or an unreadable
    certificate file."""


class ProducerError(OscIntError):
    """`make_certificate` writes no certificate (an input outside the tables of contract section 4, in either
    column, or a hypothesis that fails or is undecided)."""


class FloatInputError(ProducerError, TypeError):
    """A Python float among the inputs of `make_certificate`: numbers are exact rationals written as strings."""


def _bytes(raw, what):
    if isinstance(raw, (bytes, bytearray, memoryview)):
        return bytes(raw)
    raise UsageError(f"{what}: bytes are required, not {type(raw).__name__} (encode text as UTF-8 first)")


def _digits(digits):
    if isinstance(digits, bool) or not isinstance(digits, int) or not 10 <= digits <= 200:
        raise UsageError("digits must be an integer between 10 and 200")
    return digits


def _freeze(entry):
    return types.MappingProxyType(dict(entry))


@dataclass(frozen=True)
class PinnedRegistry:
    """A statement list, validated exactly as the command line validates it, with the SHA-256 of its bytes and
    whether that hash was required to have a given value (`pinned`, reported as `statements_pinned`)."""
    sha256: str
    pinned: bool
    _statements: Mapping[str, Mapping[str, Any]] = field(repr=False, compare=False)

    @classmethod
    def from_bytes(cls, raw: bytes, expected_sha256: str | None) -> PinnedRegistry:
        """Validate the statement list `raw`. With `expected_sha256` (hexadecimal, any letter case) the list must
        have that SHA-256 (`--expect-statements-sha256`); with None it is accepted unpinned. Raises RegistryError."""
        raw = _bytes(raw, "statement list")
        if expected_sha256 is not None and not isinstance(expected_sha256, str):
            raise UsageError("expected_sha256 must be a string or None")
        try:
            statements, sha = _C.parse_statements(raw)
        except _C.CertError as e:
            raise RegistryError(str(e)) from None
        if expected_sha256 is not None and expected_sha256.lower() != sha:
            raise RegistryError(f"the statement list has SHA-256 {sha}, not the expected {expected_sha256}")
        frozen = types.MappingProxyType({k: _freeze(v) for k, v in statements.items()})
        return cls(sha256=sha, pinned=expected_sha256 is not None, _statements=frozen)

    @classmethod
    def from_file(cls, path: str | os.PathLike[str], expected_sha256: str | None) -> PinnedRegistry:
        """`from_bytes` on the content of the file at `path`. An unreadable file raises RegistryError."""
        try:
            with open(path, "rb") as f:
                raw = f.read()
        except OSError as e:
            raise RegistryError(f"cannot read the statement list: {e}") from None
        return cls.from_bytes(raw, expected_sha256)

    @property
    def labels(self) -> tuple[str, ...]:
        return tuple(self._statements)

    def entry(self, label: str) -> Mapping[str, Any]:
        """The statement list's entry for `label` (read-only). KeyError if there is none."""
        return self._statements[label]


@dataclass(frozen=True, eq=False)
class CheckResult:
    """A verdict of the checker. `verdict_json` is exactly what `python -m oscint_cert check` prints for the same
    bytes, statement list, pin and precision; `verdict` parses it afresh on every access."""
    status: Status
    reasons: tuple[str, ...]
    certificate_sha256: str
    statements_sha256: str
    statements_pinned: bool
    verdict_json: str = field(repr=False)

    @property
    def verdict(self) -> dict[str, Any]:
        """The full verdict (contract section 5) as a new dict."""
        return json.loads(self.verdict_json)

    @property
    def exit_code(self) -> int:
        """The exit code of `check` for this verdict: 0 CERTIFIED, 1 REJECTED, 2 UNRESOLVED."""
        return _EXIT[self.status]

    def __bool__(self):
        raise TypeError("a CheckResult has no truth value: compare result.status with 'CERTIFIED'")


def verify_bytes(raw: bytes, registry: PinnedRegistry, *, digits: int = 30) -> CheckResult:
    """Check the certificate whose bytes are `raw` against `registry`. Bad content is a REJECTED result, never an
    exception; a wrong argument raises UsageError."""
    raw = _bytes(raw, "certificate")
    if not isinstance(registry, PinnedRegistry):
        raise UsageError("registry must be a PinnedRegistry")
    v = _C.check_bytes(raw, registry._statements, registry.sha256, _digits(digits), pinned=registry.pinned)
    text = json.dumps(v, indent=1, sort_keys=True) + "\n"  # the command line's print() adds the newline
    return CheckResult(status=v["status"], reasons=tuple(v["reasons"]), certificate_sha256=v["certificate_sha256"],
                       statements_sha256=v["statements_sha256"], statements_pinned=v["statements_pinned"],
                       verdict_json=text)


def verify_file(path: str | os.PathLike[str], registry: PinnedRegistry, *, digits: int = 30) -> CheckResult:
    """`verify_bytes` on the content of the file at `path`. An unreadable file raises UsageError (exit code 3)."""
    try:
        with open(path, "rb") as f:
            raw = f.read()
    except OSError as e:
        raise UsageError(f"cannot read the certificate: {e}") from None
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
    if not isinstance(registry, PinnedRegistry):
        raise UsageError("registry must be a PinnedRegistry")
    digits = _digits(digits)
    _reject_floats(inputs)
    if isinstance(inputs, Mapping) and not isinstance(inputs, dict):
        inputs = dict(inputs)
    try:
        cert = _C.make(kind, inputs, registry._statements, digits)
    except _R.Unresolved as e:
        raise ProducerError(f"no certificate: beyond the supported range or budget: {e}") from None
    except (ValueError, KeyError, TypeError, RecursionError) as e:  # CertError is a ValueError
        raise ProducerError(str(e)) from None
    return (json.dumps(cert, indent=1, sort_keys=True) + "\n").encode("utf-8")


def kinds() -> dict[str, dict[str, Any]]:
    """The certificate kinds, their statement labels and assumptions (the output of `python -m oscint_cert kinds`)."""
    return _C.kinds_table()
