# SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>
#
# SPDX-License-Identifier: Apache-2.0
"""TEST ONLY. The test-only internal path of certificate contract 0.3, section 8 (docs/contract/certificate-v0.3.md).

This private module of the test suite is the only code that passes a value for the activation of `hop-entry` to the
checker: it calls the internal checking function `oscint_cert.cert._check_bytes` with `activation=` given
explicitly. It is not part of the package `oscint_cert` (it lives in `python/tests/`, which is neither installed nor
imported by the package), no command-line option or public API function reaches it, and no environment variable,
certificate or manifest is read by it. Every verdict it returns has `checker` ending in `+activation-test` (added by
`_check_bytes` whenever a value is passed). The rows of the matrix with `act` `on` (`iface` `internal`) run here.
"""
import json

from oscint_cert import api as _api
from oscint_cert import cert as _C


def check_with_activation(raw, registry, activated, *, acceptance=None, require_format=None, digits=30):
    """The verdict (a dict) for the certificate bytes `raw`, with the same argument handling as
    `oscint_cert.api.verify_bytes` (the same trust inputs: a `PinnedRegistry`, a `PinnedAcceptance`, `require_format`)
    and the activation of `hop-entry` given explicitly as `activated` (a bool). Errors are those of `verify_bytes`."""
    if not isinstance(activated, bool):
        raise TypeError("activated must be a bool")
    raw = _api._bytes(raw, "certificate", _api.CERT_LIMIT)
    statements, sha, pinned, acceptance_state, require_03 = _api._trust_state(registry, acceptance, require_format)
    digits = _api._digits(digits)
    try:
        v = _C._check_bytes(raw, statements, sha, digits, pinned=pinned, acceptance=acceptance_state,
                            require_03=require_03, activation=activated)
    except _C.AcceptanceError as e:
        raise _api.AcceptanceError(str(e)) from None
    except _C.TransportError as e:
        raise _api.TransportError(str(e)) from None
    return json.loads(json.dumps(v, indent=1, sort_keys=True))  # exactly what would be printed
