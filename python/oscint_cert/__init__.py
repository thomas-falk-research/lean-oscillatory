# SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>
#
# SPDX-License-Identifier: Apache-2.0
"""oscint_cert: certificates for evaluated OscInt statements, and the one checker that may say CERTIFIED.

Contract: docs/contract/certificate-v0.md (version 0.1 revision 3) as amended by docs/contract/certificate-v0.2.md
(version 0.2 revision 1) in the OscInt repository, with the gated kind `hop-entry` of its section 8 (revision 2;
never CERTIFIED: the gate is a constant, applied after rule 5, and lifting it is a later decision; statement HOP-E is
proved in Lean, see docs/STATUS.md). Standard
library only. The typed API
(`PinnedRegistry`, `verify_bytes`, `verify_file`, `make_certificate`, `kinds`) is in `oscint_cert.api`.
"""
__version__ = "0.4.1"
CERT_FORMAT = "oscint-certificate/0.2"                              # what `make` writes (contract 0.2, section 6)
CERT_FORMATS = ("oscint-certificate/0.1", "oscint-certificate/0.2")  # what `check` accepts
VERDICT_FORMAT = "oscint-verdict/0.2"

# after the constants: api imports cert, which imports them from this package
from .api import (CheckResult, FloatInputError, OscIntError, PinnedRegistry, ProducerError,  # noqa: E402
                  RegistryError, RegistryTransportError, Status, TransportError, UsageError, kinds,
                  make_certificate, verify_bytes, verify_file)

__all__ = ["__version__", "CERT_FORMAT", "CERT_FORMATS", "VERDICT_FORMAT", "CheckResult", "FloatInputError",
           "OscIntError", "PinnedRegistry", "ProducerError", "RegistryError", "RegistryTransportError", "Status",
           "TransportError", "UsageError", "kinds", "make_certificate", "verify_bytes", "verify_file"]
