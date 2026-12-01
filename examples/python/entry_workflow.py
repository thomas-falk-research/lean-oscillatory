#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>
# SPDX-License-Identifier: Apache-2.0
"""Experimental example (packet ADOPT, milestone M0): from a supported input to kept evidence, with the Python
checker, and optionally the same raw bytes checked by the independent Rust checker.

Run from the repository root, with the package importable (installed, or from the source tree):

    PYTHONPATH=python python3 examples/python/entry_workflow.py --statements stamps/statements.json \
        --expect-statements-sha256 <SHA-256 of the statement list, from trusted release metadata> \
        [--rust-checker rust/oscint-cert/target/release/oscint-cert] [--out <new directory>]

`--local-self-pin` instead of `--expect-statements-sha256` hashes the given file itself: that shows byte identity
with this checkout and nothing about trust, and every line of output says so.

Steps, each with the outcome it must have (the script exits 0 only if every step ends as stated):
1. lattice-envelope, d = 1, t = 2: produced by the untrusted producer, CERTIFIED by `verify_bytes` (statement LS-D);
2. hop-entry, Hermitian nearest-neighbour hopping 1/2 on Z, t = 1/2, from site 0 to site 1: UNRESOLVED, because the
   kind is gated (contract 0.2, section 8) until the owner lifts the gate; the certificate is still made;
3. a non-Hermitian stencil: refused by the producer (`ProducerError`), no certificate;
4. a Python float as an exact input: refused (`FloatInputError`);
5. a wrong pin: the registry is refused (`RegistryError`), no verdict.
With `--rust-checker`, the raw certificates of steps 1 and 2 are checked again by the Rust checker in a subprocess
with a deadline: status, certificate digest and statement must be equal, and every recomputed enclosure of the one
must intersect the corresponding enclosure of the other (each checker computes its own enclosure, at its own
precision, so their end points differ; enclosures of the same number that do not intersect would show a defect). With `--out`, the raw
certificate and verdict bytes of steps 1 and 2 and their SHA-256 sums are written to a new directory.

A CERTIFIED verdict is conditional on the pinned statement list, the stated assumptions and the checker's
correctness (neither checker is formally verified); it is not a validation of a physical model. Exit codes: 0 every
step as expected, 1 some step not as expected, 2 usage error.
"""
import argparse
import hashlib
import json
import os
import subprocess
import sys
import tempfile
from fractions import Fraction

import oscint_cert as oc

HERMITIAN = {"d": 1, "hops": [{"z": [1], "re": "1/2", "im": "0"}, {"z": [-1], "re": "1/2", "im": "0"}],
             "t": "1/2", "degree": 12, "source": [0], "target": [1], "domain": {"type": "infinite"}, "digits": 20}
NON_HERMITIAN = dict(HERMITIAN, hops=[{"z": [1], "re": "1/2", "im": "1/3"}, {"z": [-1], "re": "1/2", "im": "1/3"}])


def rust_check(binary, cert_path, statements, pin):
    """The Rust checker's verdict on the same raw file, in its own process with a deadline (a stalled read is a
    transport failure, never a verdict)."""
    try:
        p = subprocess.run([binary, "check", cert_path, "--statements", statements, "--expect-statements-sha256", pin],
                           capture_output=True, timeout=120, check=False)
    except subprocess.TimeoutExpired:
        return None, "deadline exceeded"
    if p.returncode == 3:
        return None, "transport error: " + p.stderr.decode("utf-8", "replace")[:500]
    return json.loads(p.stdout), None


def enclosures_intersect(a, b):
    """True iff `a` and `b` have the same structure and every interval {lo, hi} of one meets the other's."""
    if isinstance(a, dict) and set(a) == {"lo", "hi"} and isinstance(b, dict) and set(b) == {"lo", "hi"}:
        return max(Fraction(a["lo"]), Fraction(b["lo"])) <= min(Fraction(a["hi"]), Fraction(b["hi"]))
    if isinstance(a, dict) and isinstance(b, dict) and set(a) == set(b):
        return all(enclosures_intersect(a[k], b[k]) for k in a)
    return a == b


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("--statements", required=True)
    pin = ap.add_mutually_exclusive_group(required=True)
    pin.add_argument("--expect-statements-sha256")
    pin.add_argument("--local-self-pin", action="store_true")
    ap.add_argument("--rust-checker")
    ap.add_argument("--out")
    a = ap.parse_args()

    with open(a.statements, "rb") as f:
        raw_list = f.read()
    if a.local_self_pin:
        expected = hashlib.sha256(raw_list).hexdigest()
        note = " [LOCAL SELF-PIN: byte identity with this checkout only, not trust]"
    else:
        expected, note = a.expect_statements_sha256, ""
    if a.out and os.path.exists(a.out):
        print(f"--out {a.out} exists; give a new directory", file=sys.stderr)
        return 2

    ok = True

    def report(step, good, text):
        nonlocal ok
        ok = ok and good
        print(f"{'OK  ' if good else 'FAIL'} step {step}: {text}{note}")

    try:
        reg = oc.PinnedRegistry.from_bytes(raw_list, expected)
    except oc.RegistryError as e:
        print(f"FAIL the statement list is refused against the given pin: {e}")
        return 1
    print(f"statement list {reg.sha256}, pinned: {reg.pinned}{note}")

    kept = {}
    cert1 = oc.make_certificate("lattice-envelope", {"d": 1, "t": "2"}, reg)
    r1 = oc.verify_bytes(cert1, reg)
    report(1, r1.status == "CERTIFIED", f"lattice-envelope {r1.status} (exit {r1.exit_code}), statement "
           f"{r1.verdict['statement']['label']}, enclosure [{r1.verdict['recomputed']['lo']}, "
           f"{r1.verdict['recomputed']['hi']}], certificate {r1.certificate_sha256}")
    kept["lattice-envelope"] = (cert1, r1)

    cert2 = oc.make_certificate("hop-entry", HERMITIAN, reg)
    r2 = oc.verify_bytes(cert2, reg)
    gated = r2.status == "UNRESOLVED" and any("gated" in x for x in r2.reasons)
    report(2, gated, f"hop-entry {r2.status} (exit {r2.exit_code}): {'; '.join(r2.reasons)[:160]}")
    kept["hop-entry"] = (cert2, r2)

    try:
        oc.make_certificate("hop-entry", NON_HERMITIAN, reg)
        report(3, False, "a non-Hermitian stencil was accepted by the producer")
    except oc.ProducerError as e:
        report(3, True, f"non-Hermitian stencil refused by the producer: {str(e)[:120]}")

    try:
        oc.make_certificate("lattice-envelope", {"d": 1, "t": 2.0}, reg)
        report(4, False, "a float input was accepted")
    except oc.FloatInputError:
        report(4, True, "a float input is refused (write exact rationals as strings)")

    wrong = ("0" if expected[0] != "0" else "1") + expected[1:]
    try:
        oc.PinnedRegistry.from_bytes(raw_list, wrong)
        report(5, False, "a wrong pin was accepted")
    except oc.RegistryError:
        report(5, True, "a wrong pin is refused: no registry, no verdict")

    if a.out:
        os.makedirs(a.out)
        sums = []
        for name, (cert, res) in kept.items():
            for suffix, data in (("certificate.json", cert), ("verdict.json", res.verdict_json.encode())):
                fn = f"{name}.{suffix}"
                with open(os.path.join(a.out, fn), "xb") as f:
                    f.write(data)
                sums.append(f"{hashlib.sha256(data).hexdigest()}  {fn}")
        with open(os.path.join(a.out, "SHA256SUMS"), "x", encoding="ascii") as f:
            f.write("\n".join(sums) + "\n")
        print(f"evidence written to {a.out} (raw bytes and SHA256SUMS; the pin is not taken from there)")

    if a.rust_checker:
        for name, (cert, res) in kept.items():
            path = os.path.join(a.out, f"{name}.certificate.json") if a.out else None
            if path is None:
                fd, path = tempfile.mkstemp(suffix=".json")
                with os.fdopen(fd, "wb") as f:
                    f.write(cert)
            v, err = rust_check(a.rust_checker, path, a.statements, expected)
            if not a.out:
                os.unlink(path)
            if v is None:
                report("R", False, f"{name}: Rust checker gave no verdict ({err})")
                continue
            same = (v["status"] == res.status and v["certificate_sha256"] == res.certificate_sha256
                    and v["statement"]["commitment"] == res.verdict["statement"]["commitment"]
                    and enclosures_intersect(v.get("recomputed"), res.verdict.get("recomputed")))
            report("R", same, f"{name}: Rust checker {v['checker']} says {v['status']}; status, certificate digest "
                   f"and statement {'equal, enclosures intersect' if same else 'DISAGREE'}")

    print("RESULT", "every step as expected" if ok else "some step NOT as expected")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
