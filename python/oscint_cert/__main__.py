# SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>
#
# SPDX-License-Identifier: Apache-2.0
"""Command line: python -m oscint_cert {make,check,kinds} ...   JSON on stdout, diagnostics on stderr.

Exit codes: 0 CERTIFIED (check) or certificate written (make); 1 REJECTED; 2 UNRESOLVED; 3 for the command line, a
transport error (an unreadable file, a certificate of more than 1 MiB, a statement list or an acceptance manifest of
more than 8 MiB), an unusable or unexpected statement list, an acceptance manifest that fails a check of contract 0.3
section 2 (also a certificate that does not parse to format 0.3 when acceptance pins or `--require-format 0.3` are
given), or a `make` that cannot produce a certificate.

Grammar (contract 0.3, section 7): options in full (no abbreviations), as `--name value` or `--name=value`, each at
most once; a repeated option, an abbreviation, an unknown option or a missing value is a usage error (exit code 3).
"""
import argparse
import json
import sys

from . import cert as C
from . import rational as R


class _Parser(argparse.ArgumentParser):
    def error(self, message):  # argparse exits 2 by default, which is the code for UNRESOLVED
        self.print_usage(sys.stderr)
        print(f"oscint_cert: error: {message}", file=sys.stderr)
        raise SystemExit(3)


class _Once(argparse.Action):
    """Store the option's value; the option given a second time is a usage error (contract 0.3, section 7)."""

    def __call__(self, parser, namespace, values, option_string=None):
        seen = namespace.__dict__.setdefault("_given_once", set())
        if self.dest in seen:
            parser.error(f"argument {option_string}: given more than once")
        seen.add(self.dest)
        setattr(namespace, self.dest, values)


def _parser():
    p = _Parser(prog="oscint_cert", description=(__doc__ or "oscint_cert").splitlines()[0],  # no docstring under -OO
                allow_abbrev=False)
    sub = p.add_subparsers(dest="cmd", required=True, parser_class=_Parser)
    mk = sub.add_parser("make", help="compute a certificate (not trusted until checked)", allow_abbrev=False)
    mk.add_argument("kind", choices=sorted(C.KINDS))
    mk.add_argument("--inputs", required=True, action=_Once,
                    help="JSON object; rationals as strings such as \"7/2\" or \"0.25\"")
    mk.add_argument("--statements", required=True, action=_Once, help="path to stamps/statements.json")
    mk.add_argument("--digits", type=int, default=30, action=_Once)
    mk.add_argument("--contract", choices=C.CONTRACT_VERSIONS, default="0.2", action=_Once,
                    help="the certificate format to write: 0.2 (the default) or 0.3 (contract 0.3)")
    ck = sub.add_parser("check", help="check a certificate; the only command whose verdict may be CERTIFIED",
                        allow_abbrev=False)
    ck.add_argument("certificate", help="path to a certificate, or - for stdin")
    ck.add_argument("--statements", required=True, action=_Once)
    ck.add_argument("--expect-statements-sha256", metavar="HEX", action=_Once,
                    help="refuse to check unless the statement list has this SHA-256 (from the release notes)")
    ck.add_argument("--acceptance", metavar="MANIFEST", action=_Once,
                    help="an acceptance manifest (contract 0.3); needs --expect-acceptance-sha256 and a pinned list")
    ck.add_argument("--expect-acceptance-sha256", metavar="HEX", action=_Once,
                    help="the manifest's SHA-256, from a source you trust (never from the certificate or manifest)")
    ck.add_argument("--require-format", choices=("0.3",), action=_Once,
                    help="give no verdict unless the certificate parses to format oscint-certificate/0.3")
    ck.add_argument("--digits", type=int, default=30, action=_Once,
                    help="working precision in decimal digits, 10 to 200")
    sub.add_parser("kinds", help="list certificate kinds, their statements and assumptions", allow_abbrev=False)
    return p


def _trust_inputs(a, statements, sha):
    """Contract 0.3, section 2, steps 2 to 8 (step 1, the statement list, is done): the acceptance pair, or None."""
    if (a.acceptance is None) != (a.expect_acceptance_sha256 is None):  # step 2
        raise C.UsageError03("--acceptance and --expect-acceptance-sha256 are given both or neither "
                             "(contract 0.3, section 2, step 2)")
    if a.acceptance is None:
        return None
    if a.expect_statements_sha256 is None:  # step 3 (a given expected SHA-256 has matched in step 1)
        raise C.UsageError03("an acceptance manifest needs a pinned statement list: --expect-statements-sha256 "
                             "(contract 0.3, section 2, step 3)")
    try:  # step 4: at most 8 MiB + 1 bytes are read
        raw = C.read_file_limited(a.acceptance, C.ACCEPTANCE_LIMIT, "acceptance manifest")
    except C.TransportError as e:
        raise C.AcceptanceError(f"acceptance manifest (contract 0.3, section 2, step 4): {e}") from None
    return C._validate_acceptance(raw, a.expect_acceptance_sha256, statements, sha)  # steps 5 to 8


def main(argv=None):
    """The command line; returns the exit code (also usable as a console-script entry point, `oscint-cert`).
    `argv` defaults to sys.argv[1:]. A wrong command line raises SystemExit(3); `--help` raises SystemExit(0)."""
    a = _parser().parse_args(argv)
    try:
        if a.cmd == "kinds":
            print(json.dumps(C.kinds_table(), indent=1, sort_keys=True))
            return 0
        if not 10 <= a.digits <= 200:
            raise C.CertError("--digits must be between 10 and 200")
        statements, sha = C.load_statements(a.statements)
        if a.cmd == "make":
            try:
                cert = C.make(a.kind, C.loads_certificate(a.inputs), statements, a.digits, a.contract)
            except R.Unresolved as e:
                raise C.CertError(f"no certificate: beyond the supported range or budget: {e}") from None
            print(json.dumps(cert, indent=1, sort_keys=True))
            if a.kind in C.GATED and a.contract == "0.2":
                print(f"oscint_cert: note: certificate written, but `check` answers UNRESOLVED for it: "
                      f"{C.GATED[a.kind]}", file=sys.stderr)
            elif a.kind == "hop-entry" and not C.HOP_ENTRY_ACTIVATED:
                print(f"oscint_cert: note: certificate written (format 0.3), but `check` answers UNRESOLVED for it: "
                      f"{C.ACTIVATION_GATE}", file=sys.stderr)
            return 0
        want = a.expect_statements_sha256
        if want is not None and want.lower() != sha:
            raise C.CertError(f"the statement list has SHA-256 {sha}, not the expected {want}")
        acceptance = _trust_inputs(a, statements, sha)  # contract 0.3, section 2: before the certificate is read
        # at most 1 MiB + 1 bytes are read, from a file, a pipe, a device or standard input (contract 0.2, section 5)
        if a.certificate == "-":
            stdin = getattr(sys.stdin, "buffer", None)
            if stdin is None:
                raise C.TransportError("cannot read the certificate: no standard input")
            raw = C.read_limited(stdin, C.CERT_LIMIT, "certificate")
        else:
            raw = C.read_file_limited(a.certificate, C.CERT_LIMIT, "certificate")
        # sha: of the bytes just parsed; step 9 of contract 0.3 section 2 is decided inside (AcceptanceError)
        v = C._check_bytes(raw, statements, sha, a.digits, pinned=want is not None, acceptance=acceptance,
                           require_03=a.require_format is not None)
        print(json.dumps(v, indent=1, sort_keys=True))
        return {"CERTIFIED": 0, "REJECTED": 1, "UNRESOLVED": 2}[v["status"]]
    except C.TransportError as e:  # not a verdict: the input was not examined (also an AcceptanceError)
        print(f"oscint_cert: error: transport: {e}", file=sys.stderr)
        return 3
    except (C.CertError, OSError, ValueError, KeyError, RecursionError) as e:  # e.g. --inputs nested too deeply
        print(f"oscint_cert: error: {e}", file=sys.stderr)
        return 3


if __name__ == "__main__":
    sys.exit(main())
