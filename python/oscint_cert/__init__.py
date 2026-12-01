# SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>
#
# SPDX-License-Identifier: Apache-2.0
"""oscint_cert: certificates for evaluated OscInt statements, and the one checker that may say CERTIFIED.

Contract: docs/contract/certificate-v0.md (version 0.1 revision 3) as amended by docs/contract/certificate-v0.2.md
(version 0.2 revision 2) in the OscInt repository, with the gated kind `hop-entry` of its section 8 (never CERTIFIED
under formats 0.1 and 0.2: the gate is a constant, applied after rule 5; statement HOP-E is proved in Lean, see
docs/STATUS.md), and the opt-in strict format `oscint-certificate/0.3` of docs/contract/certificate-v0.3.md (version
0.3 revision 1: a pinned statement list, and for a theorem-bearing kind a pinned acceptance manifest that lists the
cited statement; `hop-entry` under 0.3 only in a build whose activation constant is true, which 0.5.0 is not).
Standard library only. The typed API (`PinnedRegistry`, `PinnedAcceptance`, `verify_bytes`, `verify_file`,
`make_certificate`, `kinds`) is in `oscint_cert.api`.
"""
__version__ = "0.5.0"
CERT_FORMAT = "oscint-certificate/0.2"                              # what `make` writes by default (contract 0.2, s. 6)
CERT_FORMATS = ("oscint-certificate/0.1", "oscint-certificate/0.2")  # the legacy formats: `check` answers a 0.2 verdict
VERDICT_FORMAT = "oscint-verdict/0.2"
CERT_FORMAT_03 = "oscint-certificate/0.3"   # the opt-in strict format (contract 0.3, section 1): `make --contract 0.3`
VERDICT_FORMAT_03 = "oscint-verdict/0.3"    # the verdict of a certificate that parses to format 0.3 (contract 0.3)

# after the constants: api imports cert, which imports them from this package
from .api import (AcceptanceError, CheckResult, FloatInputError, OscIntError, PinnedAcceptance,  # noqa: E402
                  PinnedRegistry, ProducerError, RegistryError, RegistryTransportError, Status, TransportError,
                  UsageError, kinds, make_certificate, verify_bytes, verify_file)

__all__ = ["__version__", "CERT_FORMAT", "CERT_FORMATS", "VERDICT_FORMAT", "CERT_FORMAT_03", "VERDICT_FORMAT_03",
           "AcceptanceError", "CheckResult", "FloatInputError", "OscIntError", "PinnedAcceptance", "PinnedRegistry",
           "ProducerError", "RegistryError", "RegistryTransportError", "Status", "TransportError", "UsageError",
           "kinds", "make_certificate", "verify_bytes", "verify_file"]
