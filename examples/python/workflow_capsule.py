#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>
# SPDX-License-Identifier: Apache-2.0
"""Experimental example (packet ADOPT, milestone M1, first slice): the workflow facade `oscint_cert.workflow` from an
exact model to verified evidence capsules, with the Python checker.

Run from the repository root, with the package importable (installed, or from the source tree):

    PYTHONPATH=python python3 examples/python/workflow_capsule.py --statements stamps/statements.json \
        --expect-statements-sha256 <SHA-256 of the statement list, from trusted release metadata> --out <new directory>

`--local-self-pin` instead of `--expect-statements-sha256` hashes the given file itself: that shows byte identity
with this checkout and nothing about trust; every capsule then records `pin_origin` "local-self-pin".

Steps, each with the outcome it must have (the script exits 0 only if every step ends as stated):
1. the model: the physical Hamiltonian H_phys = -Delta on Z (hopping -1, on-site 2), converted explicitly to the
   checker's convention u' = iHu by h = -h_phys; it must be the Laplacian of statement LS-D;
2. lattice-envelope at t = 2 (statement LS-D): a Verdict with status CERTIFIED; capsule written and verified (the
   replayed verdict equals verdict.json byte for byte);
3. hop-entry on the same model, t = 1/2, source 0, target 1, the degree advised by the untrusted planner for the
   radius goal 10^-6: a Verdict with status UNRESOLVED, because the kind is gated in this build; the capsule's replay
   keeps UNRESOLVED;
4. a periodic boundary: refused before the producer (UnsupportedBoundary), no request, no certificate;
5. a Python float as the time: refused (InexactNumberError);
6. (POSIX) a sweep of lattice-envelope over t in {1/2, 1, 2, 4, -4, 0} by `execute_many`, every check in a worker
   with a deadline: one CSV row per input in input order (index, t, the requested tolerance, outcome, status, lo, hi),
   exact enclosures and the tolerance as strings, the status as the checker gave it; t = 0 is kept as a producer
   failure (LS-D excludes it), never dropped and never given a status. The tolerance is the planner's goal recorded
   with the row: it is never given to the producer or the checker, and nothing here compares it with an enclosure.

A CERTIFIED verdict is conditional on the pinned statement list, the stated assumptions (the infinite lattice, the
sign convention, a datum of l1 norm 1) and the checker's correctness (not formally verified); it is not a validation
of a physical model. Exit codes: 0 every step as expected, 1 some step not as expected, 2 usage error.
"""
import argparse
import hashlib
import os
import sys

import oscint_cert as oc
from oscint_cert import model as M
from oscint_cert import workflow as W


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("--statements", required=True)
    pin = ap.add_mutually_exclusive_group(required=True)
    pin.add_argument("--expect-statements-sha256")
    pin.add_argument("--local-self-pin", action="store_true")
    ap.add_argument("--out", required=True, help="a new directory for the capsules")
    a = ap.parse_args()
    if os.path.lexists(a.out):
        print(f"--out {a.out} exists; give a new directory", file=sys.stderr)
        return 2
    with open(a.statements, "rb") as f:
        raw = f.read()
    try:
        trust = W.TrustContext.local_self_pin(raw) if a.local_self_pin else \
            W.TrustContext.from_bytes(raw, a.expect_statements_sha256)
    except oc.OscIntError as e:
        print(f"FAIL the statement list is refused against the given pin: {e}")
        return 1
    note = " [LOCAL SELF-PIN: byte identity with this checkout only, not trust]" if a.local_self_pin else ""
    print(f"statement list {trust.registry_sha256}, pin origin {trust.pin_origin}{note}")
    ok = True

    def report(step, good, text):
        nonlocal ok
        ok = ok and good
        print(f"{'OK  ' if good else 'FAIL'} step {step}: {text}")

    phys = [([1], "-1", "0"), ([-1], "-1", "0"), ([0], "2", "0")]
    model = M.from_physical_hamiltonian(1, phys)
    report(1, model.is_lattice_laplacian() and model.sign == M.SIGN_NEGATED_PHYSICAL,
           f"h = -h_phys = {[(list(h.offset), h.re.text) for h in model.hops]}, sign {model.sign!r}")

    os.makedirs(a.out)
    le = W.prepare_entry(model, [0], [5], "2", algorithm=W.ALGORITHM_LATTICE_ENVELOPE, degree=None,
                         boundary=M.Infinite())
    o = W.execute_entry(le, trust)
    good = type(o) is W.Verdict and o.status == "CERTIFIED"
    if type(o) is W.Verdict:
        p = W.write_capsule(os.path.join(a.out, "lattice-envelope"), o, le, trust)
        rep = W.verify_capsule(p, trust)
        good = good and rep.consistent and rep.replay.status == o.status
        rec = o.result.verdict["recomputed"]
        report(2, good, f"lattice-envelope {o.status} (statement {o.result.verdict['statement']['label']}), enclosure "
               f"[{rec['lo']}, {rec['hi']}], capsule {p} replayed: {'consistent' if rep.consistent else rep.problems}"
               f" (recorded pin origin {rep.pin_origin})")
    else:
        report(2, False, f"lattice-envelope gave {type(o).__name__}")

    hop = W.prepare_entry(model, [0], [1], "1/2", algorithm=W.ALGORITHM_HOP_ENTRY, degree=0, digits=20,
                          boundary=M.Infinite())
    plan = W.plan_entry(hop, "1/1000000", 64)
    if type(plan) is W.Plan:
        print(f"     planner (advice only): degree {plan.degree}, radius {plan.radius} <= 10^-6, in the conformance "
              f"envelope: {plan.in_envelope}")
        hop = plan.request
    o = W.execute_entry(hop, trust)
    if type(o) is W.Verdict:
        p = W.write_capsule(os.path.join(a.out, "hop-entry"), o, hop, trust)
        rep = W.verify_capsule(p, trust)
        gated = o.status == "UNRESOLVED" and any("gated" in x for x in o.result.reasons)
        report(3, gated and rep.consistent and rep.replay.status == "UNRESOLVED",
               f"hop-entry {o.status}: {'; '.join(o.result.reasons)[:120]}; capsule {p} replayed: "
               f"{rep.replay.status if rep.replay is not None else None}")
    else:
        report(3, False, f"hop-entry gave {type(o).__name__}")

    try:
        W.prepare_entry(model, [0], [1], "1/2", algorithm=W.ALGORITHM_HOP_ENTRY, degree=4,
                        boundary=M.Periodic((16,)))
        report(4, False, "a periodic boundary was accepted")
    except M.UnsupportedBoundary as e:
        report(4, True, f"periodic boundary refused before the producer: {str(e)[:100]}")

    try:
        W.prepare_entry(model, [0], [1], 0.5, algorithm=W.ALGORITHM_HOP_ENTRY, degree=4, boundary=M.Infinite())
        report(5, False, "a float time was accepted")
    except M.InexactNumberError:
        report(5, True, "a float time is refused (write exact rationals as strings)")

    if os.name != "posix":
        print("     step 6 skipped: execute_many runs every check in a POSIX worker")
    else:
        times = ["1/2", "1", "2", "4", "-4", "0"]
        reqs = [W.prepare_entry(model, [0], [0], t, algorithm=W.ALGORITHM_LATTICE_ENVELOPE, degree=None,
                                boundary=M.Infinite(), tolerance="1/1000000") for t in times]
        items = W.execute_many(reqs, trust, max_items=len(reqs), per_item_deadline=60.0, total_deadline=600.0,
                               total_output_cap=16 << 20)
        print("index,t,tolerance,outcome,status,lo,hi")
        for it in items:
            o = it.outcome
            status = o.status if type(o) is W.Verdict else ""
            rec = o.result.verdict["recomputed"] if type(o) is W.Verdict else {"lo": "", "hi": ""}
            tol = "" if it.request.tolerance is None else it.request.tolerance.text
            print(f"{it.index},{it.request.time.text},{tol},{o.tag},{status},{rec['lo']},{rec['hi']}")
        expected = ["verdict"] * 5 + ["producer-failure"]
        got = [it.outcome.tag for it in items]
        statuses = {it.outcome.status for it in items if type(it.outcome) is W.Verdict}
        report(6, got == expected and statuses == {"CERTIFIED"} and [it.index for it in items] == list(range(6)),
               f"sweep of {len(items)} inputs: outcomes {got}")

    sums = []
    for root, _dirs, files in sorted(os.walk(a.out)):
        for fn in sorted(files):
            fp = os.path.join(root, fn)
            with open(fp, "rb") as f:
                sums.append(f"{hashlib.sha256(f.read()).hexdigest()}  {os.path.relpath(fp, a.out)}")
    print("capsule files (SHA-256; a replay takes its pins elsewhere, never from these files):")
    print("\n".join("  " + s for s in sums))
    print("RESULT", "every step as expected" if ok else "some step NOT as expected")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
