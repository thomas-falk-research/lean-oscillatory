# SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>
#
# SPDX-License-Identifier: Apache-2.0
"""Command line: python -m oscint_cert {make,check,kinds} ...   JSON on stdout, diagnostics on stderr.

Exit codes: 0 CERTIFIED (check) or certificate written (make); 1 REJECTED; 2 UNRESOLVED; 3 for the command line, a
transport error (an unreadable file, a certificate of more than 1 MiB, a statement list of more than 8 MiB), an
unusable or unexpected statement list, or a `make` that cannot produce a certificate.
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


def main(argv=None):
    """The command line; returns the exit code (also usable as a console-script entry point, `oscint-cert`).
    `argv` defaults to sys.argv[1:]. A wrong command line raises SystemExit(3); `--help` raises SystemExit(0)."""
    p = _Parser(prog="oscint_cert", description=(__doc__ or "oscint_cert").splitlines()[0])  # no docstring under -OO
    sub = p.add_subparsers(dest="cmd", required=True, parser_class=_Parser)
    mk = sub.add_parser("make", help="compute a certificate (not trusted until checked)")
    mk.add_argument("kind", choices=sorted(C.KINDS))
    mk.add_argument("--inputs", required=True, help="JSON object; rationals as strings such as \"7/2\" or \"0.25\"")
    mk.add_argument("--statements", required=True, help="path to stamps/statements.json")
    mk.add_argument("--digits", type=int, default=30)
    ck = sub.add_parser("check", help="check a certificate; the only command whose verdict may be CERTIFIED")
    ck.add_argument("certificate", help="path to a certificate, or - for stdin")
    ck.add_argument("--statements", required=True)
    ck.add_argument("--expect-statements-sha256", metavar="HEX",
                    help="refuse to check unless the statement list has this SHA-256 (from the release notes)")
    ck.add_argument("--digits", type=int, default=30, help="working precision in decimal digits, 10 to 200")
    sub.add_parser("kinds", help="list certificate kinds, their statements and assumptions")
    a = p.parse_args(argv)
    try:
        if a.cmd == "kinds":
            print(json.dumps(C.kinds_table(), indent=1, sort_keys=True))
            return 0
        if not 10 <= a.digits <= 200:
            raise C.CertError("--digits must be between 10 and 200")
        statements, sha = C.load_statements(a.statements)
        if a.cmd == "make":
            try:
                cert = C.make(a.kind, C.loads_certificate(a.inputs), statements, a.digits)
            except R.Unresolved as e:
                raise C.CertError(f"no certificate: beyond the supported range or budget: {e}") from None
            print(json.dumps(cert, indent=1, sort_keys=True))
            if a.kind in C.GATED:
                print(f"oscint_cert: note: certificate written, but `check` answers UNRESOLVED for it: "
                      f"{C.GATED[a.kind]}", file=sys.stderr)
            return 0
        want = a.expect_statements_sha256
        if want is not None and want.lower() != sha:
            raise C.CertError(f"the statement list has SHA-256 {sha}, not the expected {want}")
        # at most 1 MiB + 1 bytes are read, from a file, a pipe, a device or standard input (contract 0.2, section 5)
        if a.certificate == "-":
            stdin = getattr(sys.stdin, "buffer", None)
            if stdin is None:
                raise C.TransportError("cannot read the certificate: no standard input")
            raw = C.read_limited(stdin, C.CERT_LIMIT, "certificate")
        else:
            raw = C.read_file_limited(a.certificate, C.CERT_LIMIT, "certificate")
        v = C._check_bytes(raw, statements, sha, a.digits, pinned=want is not None)  # sha: of the bytes just parsed
        print(json.dumps(v, indent=1, sort_keys=True))
        return {"CERTIFIED": 0, "REJECTED": 1, "UNRESOLVED": 2}[v["status"]]
    except C.TransportError as e:  # not a verdict: the input was not examined
        print(f"oscint_cert: error: transport: {e}", file=sys.stderr)
        return 3
    except (C.CertError, OSError, ValueError, KeyError, RecursionError) as e:  # e.g. --inputs nested too deeply
        print(f"oscint_cert: error: {e}", file=sys.stderr)
        return 3


if __name__ == "__main__":
    sys.exit(main())
