#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>
# SPDX-License-Identifier: Apache-2.0
"""One model, three levels of assurance (batch SIM, docs/statements.md).

Run from the repository root, with the package importable (installed, or from the source tree):

    PYTHONPATH=python python3 examples/python/sim_entry_journey.py

The model: the infinite chain Z, physical Hamiltonian H_phys with nearest-neighbour hopping -1 (so h = +1 in the
repository's convention u' = iHu, (Hg)(x) = g(x - 1) + g(x + 1)), datum delta_0, time t = 1/10, detector site +1.
The script computes |u(1/10, +1)|^2 three ways and says what each result is:

1. DEVELOPMENT CALCULATION: a degree-N Taylor candidate trajectory checked by the residual evaluator through
   `oscint_cert.trajectory`; its radius rests on the unproved RES-G derivation (no Lean statement states it).
2. EXACT ARITHMETIC OF A PROVED THEOREM: the hop-entry recurrence of `oscint_cert.hop` (the certificate kind
   `hop-entry` stays gated; only its arithmetic is used), whose numbers are those of the proved HOP-E
   (`OscInt.API.hopEntry`) for this model.
3. THE FROZEN STATEMENTS SIM-ENTRY-2 and SIM-ENTRY-8: the script reads their rational endpoints from
   OscInt/Statements/SimEntry.lean and checks that level 2 produced exactly those numbers. Whether the statements are
   proved and machine-checked is what docs/STATUS.md says, from the evidence; this script does not decide it.

The statements fix one amplitude, u(1/10, +1), in the convention u' = iHu with no diagonal term. A constant energy
shift (for example the discrete Laplacian Delta = H - 2 of batch LS) multiplies it by a phase: the probability
|u|^2 is unchanged, the real and imaginary parts are not (docs/statements.md, Batch SIM, clarifications).

Exit code 0 if every check holds.
"""
import re
import sys
from decimal import Decimal
from fractions import Fraction as F
from math import factorial
from pathlib import Path

from oscint_cert import hop
from oscint_cert import model as M
from oscint_cert import trajectory as T

ROOT = Path(__file__).resolve().parents[2]
T_TIME = F(1, 10)


def taylor_candidate(N):
    """V(s) = sum_k (i s t)^k / k! H^k delta_0, exactly: coefficient of s^k at site x is (i t)^k/k! (H^k delta_0)(x)."""
    walk = {0: 1}
    coeffs = {}
    for k in range(N + 1):
        ik = [(1, 0), (0, 1), (-1, 0), (0, -1)][k % 4]
        scale = T_TIME ** k / factorial(k)
        for x, w in walk.items():
            coeffs.setdefault(x, [(F(0), F(0))] * (N + 1))
            row = list(coeffs[x])
            row[k] = (ik[0] * scale * w, ik[1] * scale * w)
            coeffs[x] = row
        nxt = {}
        for x, w in walk.items():
            for z in (1, -1):
                nxt[x + z] = nxt.get(x + z, 0) + w
        walk = nxt
    return coeffs


def _down(q, digits=15):
    """q rounded down to `digits` significant decimal digits, as a decimal string (q >= 0)."""
    if q == 0:
        return "0"
    e = len(str(q.numerator // q.denominator)) if q >= 1 else -len(str(q.denominator // q.numerator)) + 1
    scale = F(10) ** (digits - e)
    n = (q * scale).numerator // (q * scale).denominator
    return str(Decimal(n).scaleb(e - digits))


def _up(q, digits=15):
    """q rounded up to `digits` significant decimal digits, as a decimal string (q >= 0)."""
    if q == 0:
        return "0"
    e = len(str(q.numerator // q.denominator)) if q >= 1 else -len(str(q.denominator // q.numerator)) + 1
    scale = F(10) ** (digits - e)
    n = -((-q * scale).numerator // (q * scale).denominator)
    return str(Decimal(n).scaleb(e - digits))


def frozen_endpoints():
    text = (ROOT / "OscInt/Statements/SimEntry.lean").read_text(encoding="utf-8")
    out = {}
    for name in ("SimEntryTwoStatement", "SimEntryEightStatement"):
        body = text.split(f"def {name} : Prop :=", 1)[1].split("theorem statement_pin", 1)[0]
        body = body.replace("u (1 / 10)", "u (TIME)")  # the time argument, not an endpoint
        out[name] = [F(int(a), int(b)) for a, b in re.findall(r"(\d+) / (\d+)", body)]
    return out


def main():
    ok = True
    stencil = M.from_physical_hamiltonian(1, [([1], "-1", "0"), ([-1], "-1", "0")])
    print("model: h of u' = iHu:", [(h.offset, str(h.re), str(h.im)) for h in stencil.hops])

    print("\n1. development calculation (residual evaluator; RES-G unproved):")
    dev_centre = {}
    for N in (2, 8):
        req = T.build_request(stencil, T_TIME, {0: 1}, taylor_candidate(N), digits=40)
        res = T.evaluate_trajectory(req, site=1, radius="gram", tolerance=T.Tolerance("probability-width", "1/1000"))
        a = res.amplitude
        ok &= res.calculation == "development-calculation" and res.tolerance.outcome == "met"
        dev_centre[N] = tuple(a.center)
        print(f"   N={N}: {res.calculation}; probability in [{_down(a.probability_lower)}, "
              f"{_up(a.probability_upper)}] (rounded outward), width {float(a.probability_upper - a.probability_lower):.3g}; "
              f"tolerance 1/1000: {res.tolerance.outcome}")

    print("\n2. exact hop-entry arithmetic (numbers of the proved HOP-E; the certificate kind stays gated):")
    computed = {}
    for N in (2, 8):
        v = dict(d=1, hops=[((1,), F(1), F(0)), ((-1,), F(1), F(0))], t=T_TIME, degree=N, source=(0,), target=(1,))
        pr, pi, r = hop.centre_and_radius(v)
        lo, hi = max(F(0), abs(pi) - r) ** 2, min(F(1), abs(pi) + r) ** 2
        ok &= pr == 0
        computed[N] = (r, pi, r, lo, hi)
        same = dev_centre[N] == (pr, pi)
        ok &= same
        print(f"   N={N}: centre {pr} + {pi} i, radius {r}, probability in [{lo}, {hi}]; "
              f"level-1 centre {'equal' if same else 'DIFFERS'}")

    print("\n3. the frozen statements (OscInt/Statements/SimEntry.lean):")
    ends = frozen_endpoints()
    for N, name in ((2, "SimEntryTwoStatement"), (8, "SimEntryEightStatement")):
        match = tuple(ends[name]) == computed[N]
        ok &= match
        print(f"   {name}: endpoints {'equal' if match else 'DIFFER from'} the level-2 numbers")
    print("\nproof status: see docs/STATUS.md (this script does not decide it)")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
