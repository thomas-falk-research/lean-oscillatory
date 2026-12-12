# SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>
#
# SPDX-License-Identifier: Apache-2.0
"""Tests of certificate contract 0.3 revision 1 (docs/contract/certificate-v0.3.md) in oscint_cert 0.5.0.

- Every row of the fixture matrix docs/contract/certificate-v0.3-fixtures.tsv (section 9): a row with `iface` `both`
  through the public API (`verify_file` and `verify_bytes`, which must agree) and through the command line,
  `python3 -I -m oscint_cert check` in a subprocess (see `run_cli`), the two agreeing on the exit code and on the
  verdict's text; a row with `iface` `internal` through the test-only path of section 8 (tests/_activation.py).
- The API-only and command-line-only cases of section 9, the activation constant (section 8), the choice of the
  verdict format (section 1), the manifest schema (section 3), and the mutation controls (section 9).

The fixtures in docs/contract/fixtures-v0.3/ are SYNTHETIC test inputs written by make_fixtures.py (never acceptance
records). Every fixture's SHA-256 is checked against SHA256SUMS before use; the five large fixtures of DERIVED.txt are
derived in a temporary directory by the rules written there and checked against the sizes and SHA-256 given there.

Run from python/:  python3 -I -m unittest -v tests.test_contract_v03     (also with -O)
"""
import collections
import concurrent.futures
import contextlib
import copy
import dataclasses
import hashlib
import importlib
import inspect
import io
import json
import os
import pickle
import re
import shutil
import subprocess
import sys
import tempfile
import unittest
from unittest import mock

import oscint_cert
from oscint_cert import api
from oscint_cert import cert as C
from oscint_cert.__main__ import main

from . import _activation, differential_v03

HERE = os.path.dirname(os.path.abspath(__file__))
PKG = os.path.dirname(HERE)                                      # python/
CONTRACT = os.path.join(PKG, "..", "docs", "contract")
FIX = os.path.join(CONTRACT, "fixtures-v0.3")                    # ../docs/contract/fixtures-v0.3 from python/
MATRIX = os.path.join(CONTRACT, "certificate-v0.3-fixtures.tsv")
COLUMNS = ["id", "iface", "cert", "list", "spin", "acc", "apin", "reqfmt", "act", "exit", "status", "vformat",
           "accepted", "apinned", "subject", "asha"]
Row = collections.namedtuple("Row", COLUMNS)
EXIT = {"CERTIFIED": 0, "REJECTED": 1, "UNRESOLVED": 2}
KEYS_02 = {"format", "status", "kind", "reasons", "checker", "statements_sha256", "statement", "numeric_rung",
           "assumptions", "recomputed", "hypothesis", "certificate_sha256", "statements_pinned"}
KEYS_03 = KEYS_02 | {"accepted", "acceptance_sha256", "acceptance_pinned", "acceptance_subject"}
NOT_FIXTURES = {"make_fixtures.py", "SHA256SUMS", "DERIVED.txt"}

# The defect each m-x-* manifest carries (written from section 3 and make_fixtures.py): the step of section 2 that
# must refuse it, and a phrase of the refusal that names that defect (its intended reason).
MX = {
    "m-x-extrakey.json": (6, "must have exactly the members"),
    "m-x-missingkey.json": (6, "must have exactly the members"),
    "m-x-toparray.json": (6, "not a JSON object"),
    "m-x-dupkey.json": (6, "duplicate member name 'format'"),
    "m-x-dupkey-esc.json": (6, "duplicate member name 'format'"),
    "m-x-number.json": (6, "log_sha256: a number"),
    "m-x-boolean.json": (6, "log_sha256: true or false"),
    "m-x-null.json": (6, "log_sha256: null"),
    "m-x-surrogate.json": (6, "not a sequence of Unicode scalar values"),
    "m-x-bom.json": (6, "a byte-order mark"),
    "m-x-badutf8.json": (6, "not UTF-8"),
    "m-x-depth33.json": (6, "nested deeper than 32"),
    "m-x-entries0.json": (6, "entries: an array of 1 to 4096"),
    "m-x-entries4097.json": (6, "entries: an array of 1 to 4096"),
    "m-x-reviews0.json": (6, "reviews: an array of 1 to 32"),
    "m-x-reviews33.json": (6, "reviews: an array of 1 to 32"),
    "m-x-duplabel.json": (6, "the label 'HOP-E' occurs twice"),
    "m-x-dupreview.json": (6, "occurs twice in one entry"),
    "m-x-upperhex.json": (6, "record_sha256: 64 characters [0-9a-f]"),
    "m-x-path-abs.json": (6, "record_path: the component ''"),
    "m-x-path-dotdot.json": (6, "record_path: the component '..'"),
    "m-x-path-dot.json": (6, "record_path: the component '.'"),
    "m-x-path-empty.json": (6, "record_path: the component ''"),
    "m-x-path-backslash.json": (6, "record_path: the component 'docs\\\\replay"),
    "m-x-path-nonascii.json": (6, "record_path: not ASCII"),
    "m-x-path-badchar.json": (6, "record_path: the component 'SYNTHETIC fixture.txt'"),
    "m-x-path-top.json": (6, "record_path: not a path under docs/replay"),
    "m-x-path-toponly.json": (6, "record_path: not a path under docs/replay"),
    "m-x-path-long.json": (6, "record_path: longer than 1024"),
    "m-x-stamp-roots.json": (6, "stamp: 'roots' is not a stamp"),
    "m-x-stamp-nested.json": (6, "stamp: a stamp path has exactly two components"),
    "m-x-stamp-pins.json": (6, "stamp: 'pins.txt' is not a stamp"),
    "m-x-fmt0.json": (6, "format: must be 'oscint-acceptance/1'"),
    "m-x-fmt2.json": (6, "format: must be 'oscint-acceptance/1'"),
    "m-x-stale.json": (7, "registry_sha256 is"),
    "m-x-own-commit.json": (8, "(HOP-E): its commitment differs"),
    "m-x-other-commit.json": (8, "(LS-D): its commitment differs"),
    "m-x-own-name.json": (8, "(HOP-E): its name differs"),
    "m-x-own-provedby.json": (8, "(HOP-E): its proved_by differs"),
    "m-x-unknownlabel.json": (8, "label 'NOPE-1' is not a label of the statement list"),
}
# certificates whose bytes parse to format 0.3 (section 1), by their construction in make_fixtures.py
PARSES_TO_03 = {"c-escvalue.json", "c-esckey.json", "c-1e400.json", "c-301digits.json", "c-1mib.json",
                "c-1mib1.json"}


def parses_to_03(name):
    return name.endswith("-0.3.json") or name in PARSES_TO_03


def _read(path):
    with open(path, "rb") as f:
        return f.read()


def sha(b):
    return hashlib.sha256(b).hexdigest()


def flip(h):
    """One hexadecimal digit changed (the matrix's `wrong`)."""
    return h[:-1] + ("0" if h[-1] != "0" else "1")


def _sums():
    out = {}
    for line in _read(os.path.join(FIX, "SHA256SUMS")).decode("ascii").splitlines():
        digest, name = line.split("  ", 1)
        out[name] = digest
    return out


def _derived_rules():
    out = {}
    for line in _read(os.path.join(FIX, "DERIVED.txt")).decode("utf-8").splitlines():
        if line.startswith("#") or not line.strip():
            continue
        name, size, digest, rule = line.split("\t")
        out[name] = (int(size.split()[0]), digest.split()[1], rule)
    return out


def _matrix():
    lines = [ln for ln in _read(MATRIX).decode("utf-8").splitlines() if ln and not ln.startswith("#")]
    if lines[0].split("\t") != COLUMNS:
        raise AssertionError(f"the matrix's columns changed: {lines[0]}")
    return [Row(*ln.split("\t")) for ln in lines[1:]]


SUMS = _sums()
DERIVED = _derived_rules()
ROWS = _matrix()
_TMP = None
_CHECKED = {}


def _derive(name, rule, size):
    """The bytes of a DERIVED.txt fixture, from its rule (two forms are written there)."""
    m = re.fullmatch(r"(\S+) followed by ASCII spaces \(0x20\) up to exactly (\d+) bytes", rule)
    if m and int(m.group(2)) == size:
        base = _read(fixture(m.group(1)))
        return base + b" " * (size - len(base))
    m = re.fullmatch(r"(\S+) with its entries replaced by (\d+) copies of its (\S+) entry, labelled X-0 to X-(\d+)",
                     rule)
    if not m or int(m.group(4)) != int(m.group(2)) - 1:
        raise AssertionError(f"DERIVED.txt: a rule this test does not know: {rule}")
    base = json.loads(_read(fixture(m.group(1))))
    one = [e for e in base["entries"] if e["label"] == m.group(3)][0]
    entries = [dict(one, label=f"X-{i}") for i in range(int(m.group(2)))]
    entries.sort(key=lambda e: e["label"])  # label order, as in m-all.json (the rule leaves the order open)
    # m-all.json is written in exactly this layout, so the derivation reproduces its layout byte for byte
    if (json.dumps(base, sort_keys=True, indent=2, ensure_ascii=False) + "\n").encode() != _read(fixture(m.group(1))):
        raise AssertionError(f"{m.group(1)} is not in the layout this derivation assumes")
    return (json.dumps(dict(base, entries=entries), sort_keys=True, indent=2, ensure_ascii=False) + "\n").encode()


def fixture(name):
    """The path of the fixture `name`, after its SHA-256 was checked (against SHA256SUMS, or DERIVED.txt for a
    derived one, which lives in the temporary directory)."""
    if name in _CHECKED:
        return _CHECKED[name]
    if name in DERIVED:
        path, want = os.path.join(_TMP, name), DERIVED[name][1]
    else:
        path, want = os.path.join(FIX, name), SUMS[name]
    got = sha(_read(path))
    if got != want:
        raise AssertionError(f"fixture {name}: SHA-256 {got}, not {want} (SHA256SUMS / DERIVED.txt)")
    _CHECKED[name] = path
    return path


def setUpModule():
    global _TMP
    _TMP = tempfile.mkdtemp(prefix="oscint-contract-v03-")
    for name, (size, _digest, rule) in DERIVED.items():
        data = _derive(name, rule, size)
        if len(data) != size:
            raise AssertionError(f"derived {name}: {len(data)} bytes, not {size}")
        with open(os.path.join(_TMP, name), "wb") as f:
            f.write(data)
    for r in ROWS:  # every fixture of the matrix checked once, before any test runs (also before threads start)
        for name in (r.cert, r.list, r.acc):
            if name != "none":
                fixture(name)
    for name in ("statements-B.json", "m-all.json"):
        fixture(name)


def tearDownModule():
    shutil.rmtree(_TMP, ignore_errors=True)


BOOT = ("import runpy, sys; sys.path.insert(0, sys.argv.pop(1)); "
        "runpy.run_module(sys.argv.pop(1), run_name='__main__', alter_sys=True)")


def run_cli(args, *, parent=PKG, module="oscint_cert", cwd=None, input_bytes=None, timeout=300):
    """`python3 -I -m oscint_cert ARGS` in a fresh interpreter, isolated (`-I`) and with this interpreter's `-O`
    flags. `-I` leaves the current directory out of sys.path, so `-m oscint_cert` alone cannot find the package
    in python/: the package's parent directory is put on sys.path explicitly and the module is run as `__main__` by
    runpy, which is what `-m` does."""
    flags = ["-O"] if sys.flags.optimize == 1 else (["-OO"] if sys.flags.optimize >= 2 else [])
    return subprocess.run([sys.executable, "-I", *flags, "-c", BOOT, parent, module, *args], cwd=cwd or _TMP,
                          input=input_bytes, stdin=None if input_bytes is not None else subprocess.DEVNULL,
                          capture_output=True, timeout=timeout)


def cli(argv):
    """The command line in this process (for the cases of section 7 that need no isolation)."""
    out, err = io.StringIO(), io.StringIO()
    with contextlib.redirect_stdout(out), contextlib.redirect_stderr(err):
        try:
            rc = main(argv)
        except SystemExit as e:
            rc = e.code
    return rc, out.getvalue(), err.getvalue()


# ---- the rows ----

def spin_value(row):
    s = sha(_read(fixture(row.list)))
    return {"absent": None, "right": s, "upper": s.upper(), "wrong": flip(s)}[row.spin]


def manifest_sha(row):
    return sha(_read(fixture(row.acc if row.acc != "none" else "m-all.json")))


def apin_value(row):
    s = manifest_sha(row)
    return {"none": None, "right": s, "upper": s.upper(), "wrong": flip(s), "len63": s[:63], "len65": s + "0",
            "nonhex": "g" * 64, "empty": ""}[row.apin]


def expected_step(row):
    """The first check of section 2 that must fail for this row (1 to 9), "certificate" for a certificate over the
    transport limit, or None for a verdict. Written from the page, independently of the implementation."""
    if row.list == "statements-unusable.json" or row.spin == "wrong":
        return 1
    if (row.acc == "none") != (row.apin == "none"):
        return 2
    pair = row.acc != "none"
    if pair and row.spin == "absent":
        return 3
    if pair and row.acc == "m-8mib1.json":
        return 4
    if pair and row.apin not in ("right", "upper"):
        return 5
    if pair and row.acc in MX:
        return MX[row.acc][0]
    if len(_read(fixture(row.cert))) > C.CERT_LIMIT:
        return "certificate"
    if (pair or row.reqfmt != "none") and not parses_to_03(row.cert):
        return 9
    return None


def cli_args(row):
    a = ["check", fixture(row.cert), "--statements", fixture(row.list)]
    if spin_value(row) is not None:
        a += ["--expect-statements-sha256", spin_value(row)]
    if row.acc != "none":
        a += ["--acceptance", fixture(row.acc)]
    if apin_value(row) is not None:
        a += ["--expect-acceptance-sha256", apin_value(row)]
    if row.reqfmt != "none":
        a += ["--require-format", row.reqfmt]
    return a


def trust_inputs(row, mod):
    """The registry and the acceptance of a row through the API of `mod` (may raise)."""
    reg = mod.PinnedRegistry.from_file(fixture(row.list), spin_value(row))
    acc = None
    if row.acc != "none" or row.apin != "none":
        raw = _read(fixture(row.acc)) if row.acc != "none" else None
        acc = mod.PinnedAcceptance.from_bytes(raw, apin_value(row), reg)
    return reg, acc, None if row.reqfmt == "none" else row.reqfmt


def api_outcome(row, mod=oscint_cert):
    """("verdict", text) or ("error", exception) through `verify_file` and `verify_bytes`, which must agree."""
    try:
        reg, acc, req = trust_inputs(row, mod)
    except mod.OscIntError as e:
        return ("error", e)
    outs = []
    for call in (lambda: mod.verify_file(fixture(row.cert), reg, acceptance=acc, require_format=req),
                 lambda: mod.verify_bytes(_read(fixture(row.cert)), reg, acceptance=acc, require_format=req)):
        try:
            outs.append(("verdict", call().verdict_json))
        except mod.OscIntError as e:
            outs.append(("error", e))
    (k1, a), (k2, b) = outs
    if k1 != k2 or (k1 == "verdict" and a != b) or (k1 == "error" and type(a) is not type(b)):
        return ("disagree", outs)
    return outs[0]


def internal_outcome(row, activated):
    reg, acc, req = trust_inputs(row, oscint_cert)
    v = _activation.check_with_activation(_read(fixture(row.cert)), reg, activated, acceptance=acc,
                                          require_format=req)
    return ("verdict", json.dumps(v, indent=1, sort_keys=True) + "\n")


def row_problems(row, out, mod=oscint_cert, internal=False):
    """Every way the outcome `out` misses the row's expected values ([] if none)."""
    step = expected_step(row)
    if (step is None) != (row.status != "NONE"):
        return [f"the test's model of section 2 disagrees with the matrix (step {step})"]
    if out[0] == "disagree":
        return [f"verify_file and verify_bytes disagree: {out[1]}"]
    if row.status == "NONE":
        if out[0] != "error":
            return [f"a verdict where none is expected: {json.loads(out[1])['status']}"]
        e = out[1]
        want = {1: mod.RegistryError, 2: mod.UsageError, 3: mod.UsageError,
                "certificate": mod.TransportError}.get(step, mod.AcceptanceError)
        p = []
        if not isinstance(e, want) or (step == "certificate" and isinstance(e, mod.AcceptanceError)):
            p.append(f"{type(e).__name__} ({e}), not {want.__name__} (step {step})")
        if isinstance(step, int) and step >= 4 and f"step {step}" not in str(e):
            p.append(f"the error does not name step {step}: {e}")
        if row.acc in MX and step == MX[row.acc][0] and MX[row.acc][1] not in str(e):
            p.append(f"not refused for its intended reason ({MX[row.acc][1]!r}): {e}")
        return p
    if out[0] != "verdict":
        return [f"no verdict: {type(out[1]).__name__}: {out[1]}"]
    v = json.loads(out[1])
    p = []
    m_raw = _read(fixture(row.acc)) if row.acc != "none" else None
    exp = {"status": row.status, "format": f"oscint-verdict/{row.vformat}",
           "statements_pinned": row.spin != "absent", "certificate_sha256": sha(_read(fixture(row.cert))),
           "statements_sha256": sha(_read(fixture(row.list))),
           "checker": mod.cert.PRODUCER + (C.ACTIVATION_TEST_SUFFIX if internal else "")}
    for k, want in exp.items():
        if type(v.get(k)) is not type(want) or v.get(k) != want:
            p.append(f"{k}: {v.get(k)!r}, not {want!r}")
    if EXIT[v["status"]] != int(row.exit):
        p.append(f"exit {EXIT[v['status']]}, not {row.exit}")
    if set(v) != (KEYS_02 if row.vformat == "0.2" else KEYS_03):
        p.append(f"keys {sorted(v)}")
    values = {"absent": None, "null": None, "true": True, "false": False}
    for col, key, set_value in (("accepted", "accepted", None), ("apinned", "acceptance_pinned", None),
                                ("subject", "acceptance_subject",
                                 json.loads(m_raw)["subject_commit"] if m_raw else None),
                                ("asha", "acceptance_sha256", sha(m_raw) if m_raw else None)):
        want = getattr(row, col)
        if want == "absent":
            if key in v:
                p.append(f"{key} present in a 0.2 verdict")
        elif key not in v:
            p.append(f"{key} missing")
        elif want == "set":
            if v[key] != set_value or set_value is None:
                p.append(f"{key}: {v[key]!r}, not {set_value!r}")
        elif v[key] is not values[want]:
            p.append(f"{key}: {v[key]!r}, not {want}")
    return p


def cli_problems(row, out, proc):
    """Agreement of the command line with the API's outcome on one row."""
    p = []
    if out[0] == "verdict":
        if proc.returncode != EXIT[json.loads(out[1])["status"]]:
            p.append(f"exit code {proc.returncode}")
        if proc.stdout.decode("utf-8") != out[1]:
            p.append("the command line's verdict differs from the API's")
        if proc.stderr:
            p.append(f"standard error: {proc.stderr[:200]!r}")
        return p
    if proc.returncode != 3 or proc.stdout != b"" or not proc.stderr:
        p.append(f"exit {proc.returncode}, stdout {proc.stdout[:100]!r}, stderr {proc.stderr[:100]!r}")
    step = expected_step(row)
    err = proc.stderr.decode("utf-8", "replace")
    if isinstance(step, int) and step >= 2 and f"step {step}" not in err:
        p.append(f"standard error does not name step {step}: {err[:300]}")
    if row.acc in MX and step == MX[row.acc][0] and MX[row.acc][1] not in err:
        p.append(f"standard error does not name the intended reason: {err[:300]}")
    return p


class DifferentialVerdicts(unittest.TestCase):
    """Plant defects in the responses, including identical bad responses on both sides."""

    def check_verdict(self, label, changes, error):
        row = next(r for r in ROWS if r.id == label)
        paths = {f: fixture(f) for f in (row.cert, row.list, row.acc) if f != "none"}
        fields = differential_v03.expected_fields(row._asdict(), paths)
        kind, data = api_outcome(row)
        self.assertEqual(kind, "verdict")
        for who in ("python", "rust"):
            def check(out):
                return differential_v03.expect(row._asdict(), int(row.exit), out, who, fields)[0]

            raw = data.encode("utf-8")
            self.assertEqual(check(raw), [])
            errors = check(changes(raw))
            self.assertEqual(len(errors), 1)
            self.assertIn(f"{who}: {error}", errors[0])

    def test_bindings(self):
        for label, key, wrong in (("L01", "statements_pinned", 1), ("L02", "statements_pinned", 0),
                                  ("L01", "certificate_sha256", "0" * 64), ("L02", "statements_sha256", "a" * 64),
                                  ("N03", "acceptance_subject", "c" * 40), ("N03", "acceptance_sha256", "0" * 64),
                                  ("N03", "acceptance_pinned", 1), ("N03", "accepted", 1),
                                  ("L01", "format", [])):
            with self.subTest(key=key, label=label):
                def change(raw):
                    obj = json.loads(raw)
                    obj[key] = wrong
                    return json.dumps(obj).encode()

                self.check_verdict(label, change, key + " mismatch")

    def test_shared_payload_errors(self):
        for label, key, wrong in (("L01", "kind", "bessel-j"), ("L08", "statement", {}),
                                  ("L01", "statement", None), ("L01", "assumptions", None),
                                  ("L09", "assumptions", []), ("N18", "reasons", ["another reason"]),
                                  ("N18", "reasons", ["file logging not activated"]),
                                  ("N18", "reasons", ["hop-entry is ready but file logging is not activated "
                                                      "in this checker build"]),
                                  ("N18", "reasons", "not activated"), ("N18", "reasons", [42])):
            with self.subTest(key=key, label=label, wrong=wrong):
                def change(raw):
                    obj = json.loads(raw)
                    obj[key] = wrong
                    return json.dumps(obj).encode()

                self.check_verdict(label, change, key + " mismatch")

        for key in ("label", "commitment", "name", "proved_by"):
            with self.subTest(key=key):
                def replace_reference(raw):
                    obj = json.loads(raw)
                    obj["statement"][key] = "wrong"
                    return json.dumps(obj).encode()

                self.check_verdict("L01", replace_reference, "statement mismatch")

        def reverse(raw):
            obj = json.loads(raw)
            obj["assumptions"].reverse()
            return json.dumps(obj).encode()

        self.check_verdict("L09", reverse, "assumptions mismatch")

    def test_wrong_transport_failure(self):
        for label in ("T23", "T51", "V21"):
            row = next(r for r in ROWS if r.id == label)._asdict()
            for who in ("python", "rust"):
                with self.subTest(label=label, who=who):
                    errors, _ = differential_v03.expect(row, 3, b"", who, {})
                    self.assertEqual(errors, [f"{who}: missing diagnostic on exit 3"])
                    for diag in (b"file missing", b"unrelated failure"):
                        errors, _ = differential_v03.expect(row, 3, b"", who, {}, stderr=diag)
                        self.assertEqual(errors, [f"{who}: wrong diagnostic for {label}"])

    def test_same_limit_on_the_wrong_input(self):
        for label, fragment in (("T23", b"entries has 4097 entries"),
                                ("T51", b"the statement list is longer than 8388608 bytes"),
                                ("V21", b"the certificate is longer than 1048576 bytes")):
            row = next(r for r in ROWS if r.id == label)._asdict()
            for who in ("python", "rust"):
                with self.subTest(label=label, who=who):
                    fake = b"could not open /tmp/" + fragment + b": No such file"
                    errors, _ = differential_v03.expect(row, 3, b"", who, {}, stderr=fake)
                    self.assertEqual(errors, [f"{who}: wrong diagnostic for {label}"])

    def test_shared_numeric_error(self):
        for label in ("L01", "L08", "L09", "L10", "N18", "O04", "O07", "O12"):
            for wrong in ({"lo": "0", "hi": "0"}, {"lo": 1, "hi": "1"}, {"lo": "0/0", "hi": "2"}):
                with self.subTest(label=label, wrong=wrong):
                    def replace_bound(raw):
                        obj = json.loads(raw)
                        if label in ("N18", "O04"):
                            obj["recomputed"]["im"] = wrong
                        else:
                            obj["recomputed"] = wrong
                        return json.dumps(obj).encode()

                    self.check_verdict(label, replace_bound, "recomputed mismatch")

    def test_right_number_wrong_claim_relation(self):
        for label in ("L01", "O12", "O04"):
            with self.subTest(label=label):
                def widen(raw):
                    obj = json.loads(raw)
                    interval = obj["recomputed"]
                    if label == "O04":
                        interval = interval["amplitude"]
                    interval["hi"] = "4"
                    return json.dumps(obj).encode()

                self.check_verdict(label, widen, "recomputed mismatch")

        def failed(raw):
            obj = json.loads(raw)
            obj["hypothesis"]["status"] = "FAIL"
            return json.dumps(obj).encode()

        self.check_verdict("L10", failed, "hypothesis mismatch")

    def test_wrong_object_right_step(self):
        row = next(r for r in ROWS if r.id == "T23")._asdict()
        wrong = (b"oscint_cert: error: transport: statement list (contract 0.3, section 2, step 6): "
                 b"entries: an array of 1 to 4096 objects is required")
        errors, _ = differential_v03.expect(row, 3, b"", "python", {}, stderr=wrong)
        self.assertEqual(errors, ["python: wrong diagnostic for T23"])

    def test_malformed(self):
        self.check_verdict("L01", lambda b: b.replace(b'"reasons"', b'"missing"'), "unexpected verdict key set")
        self.check_verdict("L01", lambda b: b'{"statements_pinned":false,' + b.lstrip()[1:],
                           "invalid verdict JSON (duplicate key 'statements_pinned')")
        self.check_verdict("L01", lambda _: b'{"x":{"a":1,"a":2}}', "invalid verdict JSON (duplicate key 'a')")
        self.check_verdict("L01", lambda _: b'[]', "verdict is not an object")
        for bad in (b"", b"NaN", b"1e9999", b"\xff", b'{"x":'):
            with self.subTest(raw=bad):
                self.check_verdict("L01", lambda _: bad, "invalid verdict JSON")


class Matrix(unittest.TestCase):
    """One test per row of docs/contract/certificate-v0.3-fixtures.tsv."""
    cli_results = {}

    @classmethod
    def setUpClass(cls):
        rows = [r for r in ROWS if r.iface == "both"]
        with concurrent.futures.ThreadPoolExecutor(max_workers=min(8, os.cpu_count() or 2)) as ex:
            futures = {r.id: ex.submit(run_cli, cli_args(r)) for r in rows}
        cls.cli_results = {k: f.result() for k, f in futures.items()}

    def run_row(self, row):
        if row.iface == "both":
            self.assertEqual(row.act, "off")
            out = api_outcome(row)
            self.assertEqual(row_problems(row, out), [], row.id)
            self.assertEqual(cli_problems(row, out, self.cli_results[row.id]), [], row.id)
        else:
            self.assertEqual((row.iface, row.act), ("internal", "on"))
            out = internal_outcome(row, True)
            self.assertEqual(row_problems(row, out, internal=True), [], row.id)

    def test_the_matrix(self):
        ids = [r.id for r in ROWS]
        self.assertEqual(len(ids), 136)
        self.assertEqual(len(set(ids)), 136)
        self.assertEqual({r.iface for r in ROWS}, {"both", "internal"})
        self.assertTrue(all((r.iface == "internal") == (r.act == "on") for r in ROWS))
        self.assertEqual(sorted(r.id for r in ROWS if r.act == "on"),
                         ["L05", "L06", "N19", "N20", "N21", "N22", "N23", "O03", "O06", "O09"])


for _row in ROWS:
    setattr(Matrix, f"test_{_row.id}", lambda self, row=_row: self.run_row(row))


class Fixtures(unittest.TestCase):
    def test_every_committed_fixture_has_its_sha256(self):
        names = set(os.listdir(FIX)) - NOT_FIXTURES - {"__pycache__"}
        self.assertEqual(names, set(SUMS))
        for name in names:
            fixture(name)

    def test_the_derived_fixtures(self):
        self.assertEqual(set(DERIVED), {"c-1mib.json", "c-1mib1.json", "m-8mib.json", "m-8mib1.json",
                                        "m-x-entries4097.json"})
        for name, (size, digest, _rule) in DERIVED.items():
            data = _read(fixture(name))
            self.assertEqual((len(data), sha(data)), (size, digest), name)

    def test_the_manifests_are_synthetic(self):
        for name in [*SUMS, *DERIVED]:
            data = _read(fixture(name))
            if name.startswith("m-") and b"record_path" in data:  # every manifest that has an entry
                self.assertIn(b"SYNTHETIC", data, name)
                self.assertIn(b'"subject_commit": "' + b"5" * 40, data, name)

    def test_the_statement_list_of_the_fixtures(self):
        """statements.json is a copy of stamps/statements.json at the commit that added the fixtures (section 9);
        statements-B.json differs from it in the commitment of LS-D only."""
        a = json.loads(_read(fixture("statements.json")))
        b = json.loads(_read(fixture("statements-B.json")))
        diff = [(x["label"], k) for x, y in zip(a["statements"], b["statements"]) for k in x if x[k] != y[k]]
        self.assertEqual(diff, [("LS-D", "commitment")])


# ---- section 8: the activation of hop-entry ----

def _row(i):
    return [r for r in ROWS if r.id == i][0]


class Activation(unittest.TestCase):
    def test_the_activation_constant_is_false(self):
        self.assertIs(C.HOP_ENTRY_ACTIVATED, False)
        pkg = os.path.join(PKG, "oscint_cert")
        src = {n: _read(os.path.join(pkg, n)).decode() for n in os.listdir(pkg) if n.endswith(".py")}
        assignments = [(n, ln) for n, s in src.items() for ln in s.splitlines()
                       if re.match(r"\s*HOP_ENTRY_ACTIVATED\s*[:=]", ln)]
        self.assertEqual(assignments, [("cert.py", "HOP_ENTRY_ACTIVATED = False")])
        for n, s in src.items():  # nothing reads an environment variable or imports anything dynamically
            for word in ("os.environ", "getenv", "importlib", "__import__", "exec(", "eval("):
                self.assertNotIn(word, s, (n, word))

    def test_no_public_parameter_or_option_reaches_it(self):
        found = []
        for mod in (oscint_cert, api, C, sys.modules["oscint_cert.__main__"]):
            for name, obj in vars(mod).items():
                if name.startswith("_"):
                    continue
                cands = [(name, obj)]
                if inspect.isclass(obj) and obj.__module__.startswith("oscint_cert"):
                    cands += [(f"{name}.{n}", getattr(obj, n)) for n in vars(obj) if not n.startswith("_")]
                for qual, fn in cands:
                    if not (inspect.isfunction(fn) or inspect.ismethod(fn)):
                        continue
                    try:
                        params = inspect.signature(fn).parameters
                    except (TypeError, ValueError):
                        continue
                    if any("activ" in p for p in params) or any(p.kind == p.VAR_KEYWORD for p in params.values()):
                        found.append(qual)
        self.assertEqual(found, [])
        self.assertIn("activation", inspect.signature(C._check_bytes).parameters)  # the internal function only
        raw = _read(fixture("c-he-0.3.json"))
        reg = api.PinnedRegistry.from_file(fixture("statements.json"), spin_value(_row("N18")))
        with self.assertRaises(TypeError):
            api.verify_bytes(raw, reg, activation=True)
        with self.assertRaises(TypeError):
            api.verify_file(fixture("c-he-0.3.json"), reg, activated=True)
        for flag in (["--activation", "true"], ["--activated"], ["--activate"], ["--activation-test"],
                     ["--hop-entry-activated", "1"], ["--act"]):
            rc, out, err = cli(cli_args(_row("N18")) + flag)
            self.assertEqual((rc, out), (3, ""), flag)

    def test_the_shipped_build_gates_row_N18(self):
        """Section 8: the shipped build, through its command line and public API, answers UNRESOLVED (gate) on row
        N18's inputs. (The brief's "row N12" is the numbering of the draft matrix of 185cffb, whose N12 was this
        case; the frozen matrix's N12 is c-lp-0.3 with m-lsd, also UNRESOLVED, and is a row of `Matrix`.)"""
        for rid in ("N18", "N19", "N20"):  # N19 and N20 are the activated rows: the same inputs, shipped build
            row = _row(rid)
            v = json.loads(api_outcome(row)[1])
            self.assertEqual((v["status"], v["reasons"], v["accepted"]), ("UNRESOLVED", [C.ACTIVATION_GATE], True))
            self.assertEqual(v["checker"], C.PRODUCER)
            p = run_cli(cli_args(row))
            self.assertEqual((p.returncode, json.loads(p.stdout)), (2, v))

    def test_the_test_path_marks_every_verdict_and_changes_only_activation(self):
        row = _row("N18")
        self.assertEqual(json.loads(internal_outcome(row, True)[1])["status"], "CERTIFIED")
        off = json.loads(internal_outcome(row, False)[1])
        self.assertEqual((off["status"], off["reasons"]), ("UNRESOLVED", [C.ACTIVATION_GATE]))
        self.assertTrue(off["checker"].endswith("+activation-test"))
        legacy = json.loads(internal_outcome(_row("L05"), True)[1])  # the 0.2 gate whatever the activation
        self.assertEqual((legacy["status"], legacy["reasons"]), ("UNRESOLVED", [C.GATED["hop-entry"]]))
        self.assertEqual(legacy["checker"], C.PRODUCER + "+activation-test")
        for r in ROWS:  # with the value False, the test path gives the shipped verdict, marked
            if r.iface == "both" and r.status != "NONE":
                shipped = json.loads(api_outcome(r)[1])
                shipped["checker"] += "+activation-test"
                self.assertEqual(json.loads(internal_outcome(r, False)[1]), shipped, r.id)
        with self.assertRaises(TypeError):
            _activation.check_with_activation(b"{}", None, "yes")


# ---- the mutation controls (section 9): copies of the package with one deliberate defect each ----

def load_copy(name, edits):
    """A test-local copy of the package under the name `name`, with `edits` ({file: [(old, new)]}, each old text
    occurring exactly once) applied, imported; and the directory that holds it."""
    parent = tempfile.mkdtemp(prefix="oscint-mutant-", dir=_TMP)
    dst = os.path.join(parent, name)
    shutil.copytree(os.path.join(PKG, "oscint_cert"), dst, ignore=shutil.ignore_patterns("__pycache__"))
    for fname, pairs in edits.items():
        path = os.path.join(dst, fname)
        s = _read(path).decode()
        for old, new in pairs:
            if s.count(old) != 1:
                raise AssertionError(f"the mutation does not apply to {fname}: {old!r}")
            s = s.replace(old, new)
        with open(path, "w", encoding="utf-8") as f:
            f.write(s)
    sys.path.insert(0, parent)
    try:
        importlib.invalidate_caches()
        mod = importlib.import_module(name)
    finally:
        sys.path.remove(parent)
    return mod, parent


def failing_rows(mod):
    """The rows with `iface` `both` whose expected values the API of `mod` misses."""
    return {r.id for r in ROWS if r.iface == "both" and row_problems(r, api_outcome(r, mod), mod)}


MUTANTS = {
    # name: (edits, the rows that must catch the defect)
    "activation_on": ({"cert.py": [("HOP_ENTRY_ACTIVATED = False", "HOP_ENTRY_ACTIVATED = True")]}, {"N18"}),
    "entry_without_commitment": ({"cert.py": [('for k in ("name", "commitment"):', 'for k in ("name",):')]},
                                 {"T45", "T46", "T50"}),
    "dotdot_path": ({"cert.py": [('or p in (".", ".."):', 'or p == ".":')]}, {"T30"}),
    "upper_hex": ({"cert.py": [('_HEX64 = re.compile("[0-9a-f]{64}")', '_HEX64 = re.compile("[0-9a-fA-F]{64}")')]},
                  {"T28"}),
    "manifest_bound_8mib_minus_1": ({"cert.py": [("ACCEPTANCE_LIMIT = 8388608", "ACCEPTANCE_LIMIT = 8388607")]},
                                    {"T54"}),
    "manifest_bound_8mib_plus_1": ({"cert.py": [("ACCEPTANCE_LIMIT = 8388608", "ACCEPTANCE_LIMIT = 8388609")]},
                                   {"T51"}),
    "no_step_9": ({"cert.py": [("if not fmt03 and pins:", "if False:")]},
                  {"L11", "L12", "L13", "L14", "V22", "V23", "V24", "V25"}),
    # N01 (le-0.3, list not pinned) stays UNRESOLVED without rule 6, by rule 7: the matrix has no reasons
    "no_rule_6": ({"cert.py": [("            if not self.pinned:\n", "            if False:\n")]}, {"N07"}),
    "no_rule_7": ({"cert.py": [("elif kind not in THEOREM_FREE and self.accepted is not True:", "elif False:")]},
                  {"N02", "N05", "N06", "N10", "N12", "N13", "N15", "N24"}),
    "accepted_always_true": ({"cert.py": [(
        'self.accepted = isinstance(pb, str) and (st["label"], st["name"], st["commitment"], pb) in \\\n'
        '            self.acceptance.tuples',
        'self.accepted = isinstance(pb, str) and (st["label"], st["name"], st["commitment"], pb) in \\\n'
        '            self.acceptance.tuples or True')]},
        {"N05", "N06", "N12", "N15", "N17", "O05", "O08"}),
    "unescaped_format_name": ({"cert.py": [(
        'return isinstance(value, dict) and isinstance(value.get("format"), str) and value["format"] == '
        'CERT_FORMAT_03',
        'return isinstance(value, dict) and isinstance(value.get("format"), str) and value["format"] == '
        'CERT_FORMAT_03 and b"\\\\u0066ormat" not in raw')]}, {"V17"}),
}


class MutationControls(unittest.TestCase):
    def test_each_deliberate_defect_is_caught_by_its_rows(self):
        for name, (edits, rows) in MUTANTS.items():
            mod, _parent = load_copy(f"oscint_cert_mutant_{name}", edits)
            self.assertNotEqual(mod.cert.__file__, C.__file__)
            self.assertEqual(failing_rows(mod), rows, name)

    def test_the_unchanged_copy_passes_every_row(self):
        mod, _parent = load_copy("oscint_cert_unchanged_copy", {})
        self.assertEqual(failing_rows(mod), set())

    def test_activation_true_in_a_test_local_copy_turns_N18_into_CERTIFIED(self):
        """Section 9: the activation constant set to true in a test-local copy turns row N18 into CERTIFIED, through
        the copy's command line and API (so the gate test above is live); the 0.2 gate stays (section 6)."""
        mod, parent = load_copy("oscint_cert_activated", MUTANTS["activation_on"][0])
        self.assertIs(mod.cert.HOP_ENTRY_ACTIVATED, True)
        row = _row("N18")
        v = json.loads(api_outcome(row, mod)[1])
        self.assertEqual((v["status"], v["reasons"], v["accepted"]), ("CERTIFIED", [], True))
        p = run_cli(cli_args(row), parent=parent, module="oscint_cert_activated")
        self.assertEqual((p.returncode, json.loads(p.stdout)["status"]), (0, "CERTIFIED"))
        p = run_cli(cli_args(_row("L04")), parent=parent, module="oscint_cert_activated")
        self.assertEqual((p.returncode, json.loads(p.stdout)["reasons"]), (2, [C.GATED["hop-entry"]]))


# ---- section 9: API-only cases ----

def registry(name="statements.json", pinned=True):
    raw = _read(fixture(name))
    return api.PinnedRegistry.from_bytes(raw, sha(raw) if pinned else None)


def acceptance(reg=None, name="m-all.json"):
    raw = _read(fixture(name))
    return api.PinnedAcceptance.from_bytes(raw, sha(raw), reg or registry())


class ApiOnly(unittest.TestCase):
    CERT = "c-le-0.3.json"

    def test_an_acceptance_with_another_registry_is_a_usage_error(self):
        acc = acceptance()
        for reg in (registry("statements-B.json"), registry(pinned=False)):
            with self.assertRaises(api.UsageError):
                api.verify_bytes(_read(fixture(self.CERT)), reg, acceptance=acc)
            with self.assertRaises(api.UsageError):
                api.verify_file(fixture(self.CERT), reg, acceptance=acc)
            with self.assertRaises(api.UsageError):  # checked before the certificate is read
                api.verify_file(os.path.join(_TMP, "no-such-file"), reg, acceptance=acc)

    def test_from_bytes_with_no_digest_or_an_unpinned_registry_is_a_usage_error(self):
        raw = _read(fixture("m-all.json"))
        with self.assertRaises(api.UsageError):
            api.PinnedAcceptance.from_bytes(raw, None, registry())
        with self.assertRaises(api.UsageError):
            api.PinnedAcceptance.from_bytes(raw, sha(raw), registry(pinned=False))
        for bad in ("m-all", raw.decode(), None, 42):
            with self.assertRaises(api.UsageError):
                api.PinnedAcceptance.from_bytes(bad, sha(raw), registry())
        with self.assertRaises(api.UsageError):
            api.PinnedAcceptance.from_bytes(raw, sha(raw).encode(), registry())
        with self.assertRaises(api.UsageError):
            api.PinnedAcceptance.from_bytes(raw, sha(raw), "statements.json")
        for ok in (bytearray(raw), memoryview(raw)):
            self.assertEqual(api.PinnedAcceptance.from_bytes(ok, sha(raw), registry()).sha256, sha(raw))

    def test_errors_are_transport_errors(self):
        self.assertTrue(issubclass(api.AcceptanceError, api.TransportError))
        self.assertTrue(issubclass(api.AcceptanceError, api.OscIntError))
        self.assertFalse(issubclass(api.AcceptanceError, api.RegistryError))
        self.assertEqual(api.AcceptanceError.exit_code, 3)
        self.assertIs(oscint_cert.AcceptanceError, api.AcceptanceError)
        self.assertIs(oscint_cert.PinnedAcceptance, api.PinnedAcceptance)
        with self.assertRaises(api.AcceptanceError):  # step 4, in memory: measured before anything else
            with mock.patch.object(C, "parse_json_03", side_effect=AssertionError("parsed")):
                api.PinnedAcceptance.from_bytes(b" " * (8388608 + 1), "0" * 64, registry())

    def test_acceptance_and_require_format_arguments(self):
        raw, reg = _read(fixture(self.CERT)), registry()
        for bad in (b"m-all", "m-all.json", C.Acceptance("a" * 64, "5" * 40, reg.sha256, frozenset()), 0):
            with self.assertRaises(api.UsageError):
                api.verify_bytes(raw, reg, acceptance=bad)
        self.assertEqual(api.verify_bytes(raw, reg, require_format="0.3").status, "UNRESOLVED")
        for bad in ("0.2", "", " 0.3", "0.30", "0.3 ", "oscint-certificate/0.3", 0.3, True, b"0.3"):
            with self.assertRaises(api.UsageError, msg=repr(bad)):
                api.verify_bytes(raw, reg, require_format=bad)
            with self.assertRaises(api.UsageError, msg=repr(bad)):
                api.verify_file(fixture(self.CERT), reg, require_format=bad)

    def test_a_pinned_acceptance_cannot_be_made_or_changed_otherwise(self):
        acc = acceptance()
        self.assertEqual((acc.sha256, acc.registry_sha256), (sha(_read(fixture("m-all.json"))), registry().sha256))
        with self.assertRaises(TypeError):
            api.PinnedAcceptance()
        with self.assertRaises(TypeError):
            api.PinnedAcceptance(_raw=b"", _registry_sha256="")
        with self.assertRaises(TypeError):
            type("Sub", (api.PinnedAcceptance,), {})
        with self.assertRaises(dataclasses.FrozenInstanceError):
            acc._raw = b"{}"
        with self.assertRaises(dataclasses.FrozenInstanceError):
            del acc._registry_sha256
        self.assertIs(copy.copy(acc), acc)
        self.assertIs(copy.deepcopy(acc), acc)
        with self.assertRaises(TypeError):
            pickle.dumps(acc)
        with self.assertRaises(TypeError):
            dataclasses.replace(acc, _raw=b"")
        if hasattr(copy, "replace"):
            with self.assertRaises(TypeError):
                copy.replace(acc, _raw=b"")
        self.assertEqual(acc, acceptance())
        self.assertIn("PinnedAcceptance(sha256=", repr(acc))

    def test_an_altered_acceptance_is_refused_at_use(self):
        raw, reg = _read(fixture(self.CERT)), registry()
        acc = acceptance()
        # in-process tampering is outside the trust boundary; the bytes held are validated again at every use
        object.__setattr__(acc, "_raw", _read(fixture("m-hope.json")))
        res = api.verify_bytes(raw, reg, acceptance=acc)  # m-hope is itself a valid manifest for this list
        self.assertEqual((res.status, res.verdict["accepted"]), ("UNRESOLVED", False))
        object.__setattr__(acc, "_raw", _read(fixture("m-x-stale.json")))
        with self.assertRaises(api.UsageError):
            api.verify_bytes(raw, reg, acceptance=acc)
        object.__setattr__(acc, "_registry_sha256", "0" * 64)
        with self.assertRaises(api.UsageError):
            api.verify_bytes(raw, reg, acceptance=acc)
        bare = object.__new__(api.PinnedAcceptance)
        with self.assertRaises(api.UsageError):
            api.verify_bytes(raw, reg, acceptance=bare)

    def test_a_cached_manifest_never_skips_the_digest(self):
        raw = _read(fixture("m-all.json"))
        acceptance()  # validated and cached
        for bad in (flip(sha(raw)), sha(raw)[:63], "g" * 64, ""):
            with self.assertRaises(api.AcceptanceError):
                api.PinnedAcceptance.from_bytes(raw, bad, registry())

    def test_the_trust_inputs_are_checked_before_the_certificate_is_read(self):
        """Section 2: steps 1 to 8 before the certificate: a certificate that cannot be read, or is over its limit,
        does not change the error of a failing trust input."""
        for rid, error, words in (("T05", api.AcceptanceError, "step 5"), ("T03", api.UsageError, "step 3"),
                                  ("T04", api.RegistryError, "statement list"), ("T22", api.AcceptanceError, "step 6"),
                                  ("L15", api.UsageError, "step 2"), ("T51", api.AcceptanceError, "step 4")):
            row = _row(rid)
            kind, e = api_outcome(row._replace(cert="c-1mib1.json"))  # a certificate over its transport limit
            self.assertIsInstance(e, error, rid)
            args = cli_args(row)
            args[1] = os.path.join(_TMP, "no-such-certificate")  # a certificate that cannot be read
            rc, out, err = cli(args)
            self.assertEqual((rc, out), (3, ""), rid)
            self.assertIn(words, err, rid)
            self.assertNotIn("cannot read the certificate", err, rid)


# ---- section 9: command-line-only cases, and the grammar of section 7 ----

class CommandLine(unittest.TestCase):
    def setUp(self):
        self.n03 = cli_args(_row("N03"))
        self.want = cli(self.n03)
        self.assertEqual(self.want[0], 0)

    def assert_usage(self, argv):
        rc, out, err = cli(argv)
        self.assertEqual((rc, out), (3, ""), argv)
        self.assertTrue(err, argv)

    def test_check_has_no_contract_option(self):
        self.assert_usage(self.n03 + ["--contract", "0.3"])
        self.assert_usage(self.n03 + ["--contract=0.3"])

    def test_abbreviations_are_refused(self):
        full = {"--statements": "--stat", "--expect-statements-sha256": "--expect-statements",
                "--acceptance": "--accept", "--expect-acceptance-sha256": "--expect-acc",
                "--require-format": "--require"}
        base = self.n03 + ["--require-format", "0.3"]
        self.assertEqual(cli(base)[0], 0)
        for name, short in full.items():
            i = base.index(name)
            self.assert_usage([*base[:i], short, *base[i + 1:]])
            self.assert_usage([*base[:i], f"{short}={base[i + 1]}", *base[i + 2:]])
        self.assert_usage(self.n03 + ["--dig", "30"])
        self.assert_usage(["make", "bessel-j", "--inputs", '{"n": 0, "x": "1"}', "--statements",
                           fixture("statements.json"), "--contr", "0.3"])

    def test_repeated_options_are_refused(self):
        for name, value in (("--acceptance", fixture("m-all.json")), ("--statements", fixture("statements.json")),
                            ("--expect-statements-sha256", spin_value(_row("N03"))),
                            ("--expect-acceptance-sha256", apin_value(_row("N03")))):
            self.assertIn(name, self.n03)
            self.assert_usage(self.n03 + [name, value])  # the same value again
            self.assert_usage(self.n03 + [f"{name}={value}"])
        for name, value in (("--require-format", "0.3"), ("--digits", "30")):
            self.assertEqual(cli(self.n03 + [name, value])[0], 0)
            self.assert_usage(self.n03 + [name, value, name, value])
            self.assert_usage(self.n03 + [name, value, f"{name}={value}"])

    def test_the_equals_form_gives_row_N03(self):
        a = self.n03
        i, j = a.index("--acceptance"), a.index("--expect-acceptance-sha256")
        for form in ([*a[:i], f"--acceptance={a[i + 1]}", *a[i + 2:]],
                     [*a[:j], f"--expect-acceptance-sha256={a[j + 1]}", *a[j + 2:]],
                     [x for k, x in enumerate(a) if k not in (i, i + 1, j, j + 1)] +
                     [f"--acceptance={a[i + 1]}", f"--expect-acceptance-sha256={a[j + 1]}"]):
            self.assertEqual(cli(form), self.want, form)

    def test_missing_values_and_wrong_required_formats(self):
        self.assert_usage(self.n03 + ["--acceptance"])
        self.assert_usage(self.n03 + ["--require-format"])
        for bad in ("0.2", "0.30", "", " 0.3", "oscint-certificate/0.3"):
            self.assert_usage(self.n03 + ["--require-format", bad])
            self.assert_usage(self.n03 + [f"--require-format={bad}"])

    def test_an_empty_value_counts_as_given(self):
        a = self.n03
        i = a.index("--acceptance")
        for form in ([*a[:i], "--acceptance", "", *a[i + 2:]], [*a[:i], "--acceptance=", *a[i + 2:]]):
            rc, out, err = cli(form)
            self.assertEqual((rc, out), (3, ""))
            self.assertIn("step 4", err)
        j = a.index("--expect-acceptance-sha256")
        rc, out, err = cli([x for k, x in enumerate(a) if k not in (i, i + 1, j, j + 1)] + ["--acceptance="])
        self.assertEqual((rc, out), (3, ""))  # an empty manifest name without its digest: given, so step 2
        self.assertIn("step 2", err)
        self.assertIn("step 5", cli(a[:-1] + [""])[2])  # an empty expected digest: step 5 (row T09)

    def test_a_dash_names_a_file_except_for_the_certificate(self):
        a = self.n03
        i, s = a.index("--acceptance"), a.index("--statements")
        with tempfile.TemporaryDirectory(dir=_TMP) as d:
            dash = [*a[:i], "--acceptance", "-", *a[i + 2:]]
            p = run_cli(dash, cwd=d, input_bytes=_read(fixture("m-all.json")))  # standard input is not read
            self.assertEqual((p.returncode, p.stdout), (3, b""))
            self.assertIn(b"step 4", p.stderr)
            shutil.copy(fixture("m-all.json"), os.path.join(d, "-"))
            p = run_cli(dash, cwd=d)
            self.assertEqual((p.returncode, p.stdout.decode()), (0, self.want[1]))
            os.remove(os.path.join(d, "-"))
            shutil.copy(fixture("statements.json"), os.path.join(d, "-"))
            p = run_cli([*a[:s], "--statements", "-", *a[s + 2:]], cwd=d)
            self.assertEqual((p.returncode, p.stdout.decode()), (0, self.want[1]))
        stdin = ["check", "-", *a[2:]]  # the certificate from standard input, with the acceptance pins
        p = run_cli(stdin, input_bytes=_read(fixture("c-le-0.3.json")))
        self.assertEqual((p.returncode, p.stdout.decode()), (0, self.want[1]))
        p = run_cli(stdin, input_bytes=_read(fixture("c-le-0.2.json")))  # a legacy certificate: step 9
        self.assertEqual((p.returncode, p.stdout), (3, b""))
        self.assertIn(b"step 9", p.stderr)

    def test_a_manifest_source_that_never_ends_is_read_to_the_bound(self):
        a = self.n03
        i = a.index("--acceptance")
        p = run_cli([*a[:i], "--acceptance", "/dev/zero", *a[i + 2:]], timeout=120)
        self.assertEqual((p.returncode, p.stdout), (3, b""))
        self.assertIn(b"step 4", p.stderr)
        self.assertIn(b"longer than 8388608 bytes", p.stderr)


# ---- section 9: make and --contract ----

EXAMPLES = [("bessel-j", {"n": 1, "x": "1"}), ("lattice-population", {"n": 1, "t": "1"}),
            ("lattice-envelope", {"d": 1, "t": "2"}),
            ("vdc-hypothesis", {"phase": [{"amp": "1", "freq": 1, "fn": "cos"}], "order": 2, "a": "-1/2",
                                "b": "1/2", "mu": "4/5", "t": "100"}),
            ("hop-entry", {"d": 1, "hops": [{"z": [1], "re": "1/2", "im": "1/3"}, {"z": [-1], "re": "1/2",
                                                                                    "im": "-1/3"}],
                           "t": "-3/4", "degree": 12, "source": [0], "target": [1], "domain": {"type": "infinite"},
                           "digits": 20})]


class Make(unittest.TestCase):
    def make_argv(self, *extra):
        return ["make", "bessel-j", "--inputs", '{"n": 1, "x": "1"}', "--statements", fixture("statements.json"),
                *extra]

    def test_contract_spellings_on_the_command_line(self):
        for extra, fmt in (([], "0.2"), (["--contract", "0.2"], "0.2"), (["--contract", "0.3"], "0.3"),
                           (["--contract=0.3"], "0.3"), (["--contract=0.2"], "0.2")):
            rc, out, err = cli(self.make_argv(*extra))
            self.assertEqual((rc, json.loads(out)["format"], err), (0, f"oscint-certificate/{fmt}", ""), extra)
        for bad in ("0.1", "0.4", "0.30", " 0.3", "oscint-certificate/0.3", ""):
            for extra in (["--contract", bad], [f"--contract={bad}"]):
                rc, out, err = cli(self.make_argv(*extra))
                self.assertEqual((rc, out), (3, ""), extra)
        for twice in (["--contract", "0.3", "--contract", "0.3"], ["--contract", "0.2", "--contract=0.3"]):
            rc, out, err = cli(self.make_argv(*twice))
            self.assertEqual((rc, out), (3, ""), twice)
        p = run_cli(self.make_argv("--contract", "0.4"))
        self.assertEqual((p.returncode, p.stdout), (3, b""))

    def test_contract_spellings_through_the_api(self):
        reg = registry()
        for kw, fmt in (({}, "0.2"), ({"contract_version": "0.2"}, "0.2"), ({"contract_version": "0.3"}, "0.3")):
            made = api.make_certificate("bessel-j", {"n": 1, "x": "1"}, reg, **kw)
            self.assertEqual(json.loads(made)["format"], f"oscint-certificate/{fmt}")
        for bad in ("0.1", "0.4", "0.30", " 0.3", "oscint-certificate/0.3", "", None, 0.3, b"0.3", True):
            with self.assertRaises(api.UsageError, msg=repr(bad)):
                api.make_certificate("bessel-j", {"n": 1, "x": "1"}, reg, contract_version=bad)
            with self.assertRaises(C.CertError, msg=repr(bad)):
                C.make("bessel-j", {"n": 1, "x": "1"}, reg._state()[0], 30, bad)

    def test_format_0_3_is_format_0_2_with_only_format_changed(self):
        reg = registry()
        for kind, inputs in EXAMPLES:
            a = json.loads(api.make_certificate(kind, inputs, reg))
            b = json.loads(api.make_certificate(kind, inputs, reg, contract_version="0.3"))
            self.assertEqual((a.pop("format"), b.pop("format")), ("oscint-certificate/0.2", "oscint-certificate/0.3"))
            self.assertEqual(a, b, kind)
            rc, out, err = cli(["make", kind, "--inputs", json.dumps(inputs), "--statements",
                                fixture("statements.json"), "--contract", "0.3"])
            self.assertEqual((rc, json.loads(out)), (0, dict(b, format="oscint-certificate/0.3")))
            if kind == "hop-entry":
                self.assertIn(C.ACTIVATION_GATE, err)

    def test_what_check_says_of_a_certificate_made_with_contract_0_3(self):
        reg, unpinned, acc = registry(), registry(pinned=False), acceptance()
        for kind, inputs in EXAMPLES:
            made = api.make_certificate(kind, inputs, reg, contract_version="0.3")
            full = api.verify_bytes(made, reg, acceptance=acc, require_format="0.3").verdict
            want = "UNRESOLVED" if kind == "hop-entry" else "CERTIFIED"
            self.assertEqual((full["status"], full["format"]), (want, "oscint-verdict/0.3"), kind)
            self.assertEqual(api.verify_bytes(made, unpinned).verdict["reasons"], [C.RULE_6])
            bare = api.verify_bytes(made, reg).verdict  # pinned list, no manifest
            self.assertEqual(bare["status"], "CERTIFIED" if kind == "bessel-j" else "UNRESOLVED", kind)
            activated = _activation.check_with_activation(made, reg, True, acceptance=acc)
            self.assertEqual(activated["status"], "CERTIFIED", kind)


# ---- section 1: the choice of the verdict format ----

class FormatChoice(unittest.TestCase):
    def test_the_fixture_certificates(self):
        for name in SUMS:
            if name.startswith("c-"):
                self.assertEqual(C.is_format_03(_read(fixture(name))), parses_to_03(name), name)
        for name in ("c-1mib.json", "c-1mib1.json"):
            self.assertTrue(C.is_format_03(_read(fixture(name))))

    def test_further_texts(self):
        f = b'"format": "oscint-certificate/0.3"'
        yes = [b"{" + f + b"}", b" \t\r\n{" + f + b"} \n", b'{"x": 1e999999, ' + f + b"}",
               b'{"x": -' + b"7" * 5000 + b", " + f + b"}", b'{"format": "oscint-certificate\\u002f0.3"}',
               b'{"\\u0066\\u006f\\u0072\\u006d\\u0061\\u0074": "oscint-certificate/0.3"}',
               b'{"p": "\\ud83d\\ude00", ' + f + b"}", b'{"p": "\xf0\x9f\x98\x80", ' + f + b"}",
               b"{" + f + b', "y": ' + b"[" * 31 + b"]" * 31 + b"}", b'{"format": "oscint-certificate/0.3", "kind": 1}']
        no = [b"", b"null", b"[" + b"{" + f + b"}]", b'{"a": {' + f + b"}}", b"{" + f + b"} x", b"{" + f + b",}",
              b"{" + f + b", " + f + b"}", b'{"format": "oscint-certificate/0.3", "format": "x"}',
              b"{" + f + b', "x": NaN}', b"{" + f + b', "x": -Infinity}', b"{" + f + b', "p": "\\ud800"}',
              b"{" + f + b', "p": "\\ude00\\ud83d"}', b"{" + f + b', "\\udfff": 1}',
              b"{" + f + b', "y": ' + b"[" * 32 + b"]" * 32 + b"}", b'{"format": "oscint-certificate/0.3\\u0000"}',
              b'{"format": "oscint-certificate\xef\xbc\x8f0.3"}', b"\xef\xbb\xbf{" + f + b"}",
              b'{"p": "\xc0\xaf", ' + f + b"}", b'{"p": "\xed\xa0\x80", ' + f + b"}", b"{" + f + b', "x": 01}',
              b"{" + f + b', "x": +1}', b"{" + f + b', "x": .5}', b'{"format": "oscint-certificate/0.3", "x": \'a\'}',
              b'{format: "oscint-certificate/0.3"}', b'{"format": "oscint-certificate/0.3" "x": 1}',
              b"{" + f + b', "x": "a\x01"}', b'{"format": ["oscint-certificate/0.3"]}']
        for t in yes:
            self.assertTrue(C.is_format_03(t), t[:80])
        for t in no:
            self.assertFalse(C.is_format_03(t), t[:80])

    def test_the_legacy_checker_on_an_object_is_unchanged(self):
        """`cert._check` on a parsed object (no bytes) is the checker of formats 0.1 and 0.2: format 0.3 is chosen
        from bytes only, and an object with format 0.3 is an unknown format there (REJECTED, a 0.2 verdict)."""
        reg = registry()
        st, s, _ = reg._state()
        obj = json.loads(_read(fixture("c-le-0.3.json")))
        v = C._check(obj, st, s)
        self.assertEqual((v["status"], v["format"], set(v)), ("REJECTED", "oscint-verdict/0.2", KEYS_02))


# ---- section 3: the manifest schema, beyond the fixtures ----

class ManifestSchema(unittest.TestCase):
    def setUp(self):
        self.base = json.loads(_read(fixture("m-all.json")))

    def defect(self, change_entry=None, **top):
        m = copy.deepcopy(self.base)
        m.update(top)
        if change_entry:
            change_entry(m["entries"][0])
        return C.manifest_defect(C.parse_json_03(json.dumps(m).encode()))

    def test_the_base_has_no_defect(self):
        self.assertIsNone(self.defect())

    def test_lengths(self):
        def setter(k, v):
            return lambda e: e.__setitem__(k, v)
        for k, hi in (("label", 128), ("name", 1024), ("proved_by", 1024)):
            self.assertIsNone(self.defect(setter(k, "\U0001f600" * hi)), k)  # counted in Unicode scalar values
            self.assertIsNotNone(self.defect(setter(k, "x" * (hi + 1))), k)
            self.assertIsNotNone(self.defect(setter(k, "")), k)
        self.assertIsNone(self.defect(setter("record_path", "docs/replay/" + "x" * 1012)))  # 1024 characters
        self.assertIsNotNone(self.defect(setter("record_path", "docs/replay/" + "x" * 1013)))
        rev = self.base["entries"][0]["reviews"][0]
        self.assertIsNone(self.defect(setter("reviews", [dict(rev, path=f"review/{i}") for i in range(32)])))
        self.assertIsNone(self.defect(entries=[dict(self.base["entries"][0], label=f"X-{i}") for i in range(4096)]))

    def test_paths_and_stamps(self):
        ok = ["docs/replay/a", "docs/replay/a/b", "docs/replay/...", "docs/replay/a+b-c_d.e", "docs/replay/.x"]
        bad = ["docs/replay", "docs/replay/", "docs/replay/a/", "/docs/replay/a", "docs//replay/a", "Docs/replay/a",
               "docs/replay/a b", "docs/replay/a:b", "docs/replay/a\nb", "docs/replay/a\x00", "docs/replay/./a",
               "docs/replay/a/..", "docs\\replay\\a", "docs/replay/é", "review/a", 7]
        for p in ok:
            self.assertIsNone(self.defect(lambda e, p=p: e.__setitem__("record_path", p)), p)
        for p in bad:
            self.assertIsNotNone(self.defect(lambda e, p=p: e.__setitem__("record_path", p)), p)
        rev = self.base["entries"][0]["reviews"][0]
        for s, good in (("stamps/x", True), ("stamps/roots.txt", True), ("stamps/statements.json", False),
                        ("stamps/roots", False), ("stamps/pins.txt", False), ("stamps", False), ("stamps/a/b", False),
                        ("review/x", False), ("stamps/", False)):
            d = self.defect(lambda e, s=s: e.__setitem__("reviews", [dict(rev, stamp=s)]))
            self.assertEqual(d is None, good, s)
        for p, good in (("review/x", True), ("review/a/b.md", True), ("review", False), ("docs/review/x", False)):
            d = self.defect(lambda e, p=p: e.__setitem__("reviews", [dict(rev, path=p)]))
            self.assertEqual(d is None, good, p)

    def test_hexadecimal_members(self):
        for k, n in (("commitment", 64), ("record_sha256", 64), ("log_sha256", 64), ("replay_commit", 40)):
            self.assertIsNotNone(self.defect(lambda e, k=k: e.__setitem__(k, "a" * (n - 1))), k)
            self.assertIsNotNone(self.defect(lambda e, k=k: e.__setitem__(k, "A" * n)), k)
        self.assertIsNotNone(self.defect(subject_commit="5" * 39))
        self.assertIsNotNone(self.defect(subject_commit="A" * 40))
        self.assertIsNotNone(self.defect(registry_sha256=self.base["registry_sha256"].upper()))


# ---- sections 4 and 5: the verdict's acceptance keys and rules 6 to 8 ----

class Rules(unittest.TestCase):
    def setUp(self):
        self.reg = registry()
        self.st, self.sha, _ = self.reg._state()
        self.le = json.loads(_read(fixture("c-le-0.3.json")))
        self.acc = acceptance()._state(self.st, self.sha)

    def test_accepted_compares_the_full_tuple(self):
        """Section 4 and section 11 item 2: the lookup is by (label, name, commitment, proved_by), not by label."""
        ls_d = self.st["LS-D"]
        for tup, want in (((ls_d["label"], ls_d["name"], ls_d["commitment"], ls_d["proved_by"]), True),
                          ((ls_d["label"], ls_d["name"] + "x", ls_d["commitment"], ls_d["proved_by"]), False),
                          ((ls_d["label"], ls_d["name"], ls_d["commitment"], ls_d["proved_by"] + "x"), False)):
            ctx = C._Contract03(True, self.acc._replace(tuples=frozenset({tup})), False)
            ctx.rule_1_passed(self.le, self.st)
            self.assertIs(ctx.accepted, want)
        ctx = C._Contract03(True, self.acc, False)
        ctx.rule_1_passed(dict(self.le, kind="bessel-j"), self.st)  # theorem-free: null
        self.assertIsNone(ctx.accepted)

    def test_the_builder_applies_rules_6_to_8_in_order(self):
        he = json.loads(_read(fixture("c-he-0.3.json")))
        cases = [((False, self.acc, True), self.le, [C.RULE_6]), ((True, None, True), self.le, [C.RULE_7_NO_MANIFEST]),
                 ((True, self.acc, False), he, [C.ACTIVATION_GATE]), ((True, self.acc, True), he, []),
                 ((True, None, False), {"kind": "bessel-j"}, []),
                 ((False, None, False), {"kind": "bessel-j"}, [C.RULE_6])]
        for args, cert, reasons in cases:
            ctx = C._Contract03(*args)
            if args[1] is not None and cert.get("statement"):
                ctx.rule_1_passed(cert, self.st)
            v = ctx.verdict("CERTIFIED", cert, [], {})
            self.assertEqual((v["status"], v["reasons"]), ("UNRESOLVED" if reasons else "CERTIFIED", reasons), args)
        ctx = C._Contract03(True, self.acc._replace(tuples=frozenset()), True)
        ctx.rule_1_passed(self.le, self.st)
        self.assertIn("rule 7", ctx.verdict("CERTIFIED", self.le, [], {})["reasons"][0])

    def run03(self, raw, acc=True):
        return api.verify_bytes(raw, self.reg, acceptance=acceptance() if acc else None).verdict

    def test_an_internal_failure_gives_accepted_null(self):
        raw = _read(fixture("c-le-0.3.json"))
        with mock.patch.object(C, "_structure", side_effect=ValueError("injected")):
            v = self.run03(raw)
        self.assertEqual((v["status"], v["format"], v["accepted"], v["acceptance_pinned"]),
                         ("UNRESOLVED", "oscint-verdict/0.3", None, True))
        self.assertIn("internal failure", v["reasons"][0])
        with mock.patch.object(C, "loads_certificate", side_effect=TypeError("injected")):
            v = self.run03(raw)
        self.assertEqual((v["status"], v["format"], v["accepted"]), ("UNRESOLVED", "oscint-verdict/0.3", None))
        with mock.patch.object(C._Contract03, "rule_1_passed", side_effect=KeyError("injected")):
            v = self.run03(raw)
        self.assertEqual((v["status"], v["accepted"]), ("UNRESOLVED", None))

    def test_a_computation_failure_is_rule_2_and_keeps_accepted(self):
        """0.2 section 4: a computation that cannot complete after rule 1 is rule 2; rule 1 has passed, so `accepted`
        is decided (section 4: null only without a pair, for a theorem-free kind, by rule 1, or after an internal
        failure)."""
        with mock.patch.object(C.kernels, "ls_d_envelope", side_effect=OverflowError("injected")):
            v = self.run03(_read(fixture("c-le-0.3.json")))
        self.assertEqual((v["status"], v["accepted"]), ("UNRESOLVED", True))
        self.assertIn("could not be completed", v["reasons"][0])

    def test_a_failure_while_choosing_the_verdict_format(self):
        """The page is silent here (see the report): without pins the legacy answer to an internal failure (a 0.2
        UNRESOLVED); with pins no verdict (step 9 cannot be satisfied)."""
        raw = _read(fixture("c-le-0.3.json"))
        with mock.patch.object(C, "is_format_03", side_effect=RuntimeError("injected")):
            v = api.verify_bytes(raw, self.reg).verdict
            self.assertEqual((v["status"], v["format"], set(v)), ("UNRESOLVED", "oscint-verdict/0.2", KEYS_02))
            with self.assertRaises(api.AcceptanceError):
                api.verify_bytes(raw, self.reg, acceptance=acceptance())
            with self.assertRaises(api.AcceptanceError):
                api.verify_bytes(raw, self.reg, require_format="0.3")

    def test_check_bytes_answers_format_0_3_without_pins(self):
        raw = _read(fixture("c-le-0.3.json"))
        v = C.check_bytes(raw, _read(fixture("statements.json")), expected_sha256=self.sha)
        self.assertEqual((v["status"], v["format"], v["accepted"], v["reasons"]),
                         ("UNRESOLVED", "oscint-verdict/0.3", None, [C.RULE_7_NO_MANIFEST]))
        v = C.check_bytes(_read(fixture("c-bj-0.3.json")), self.reg)
        self.assertEqual((v["status"], v["format"]), ("CERTIFIED", "oscint-verdict/0.3"))


if __name__ == "__main__":
    unittest.main()
