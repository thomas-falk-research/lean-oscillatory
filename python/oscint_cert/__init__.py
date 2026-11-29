# SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>
#
# SPDX-License-Identifier: Apache-2.0
"""oscint_cert: certificates for evaluated OscInt statements, and the one checker that may say CERTIFIED.

Contract: docs/contract/certificate-v0.md in the OscInt repository. Standard library only. The typed API
(`PinnedRegistry`, `verify_bytes`, `verify_file`, `make_certificate`, `kinds`) is in `oscint_cert.api`.
"""
__version__ = "0.2.2"
CERT_FORMAT = "oscint-certificate/0.1"
VERDICT_FORMAT = "oscint-verdict/0.1"

# after the constants: api imports cert, which imports them from this package
from .api import (CheckResult, FloatInputError, OscIntError, PinnedRegistry, ProducerError,  # noqa: E402
                  RegistryError, Status, UsageError, kinds, make_certificate, verify_bytes, verify_file)

__all__ = ["__version__", "CERT_FORMAT", "VERDICT_FORMAT", "CheckResult", "FloatInputError", "OscIntError",
           "PinnedRegistry", "ProducerError", "RegistryError", "Status", "UsageError", "kinds", "make_certificate",
           "verify_bytes", "verify_file"]
