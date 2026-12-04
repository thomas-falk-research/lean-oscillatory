#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>
# SPDX-License-Identifier: Apache-2.0
"""Experimental example: the typed front end `oscint_cert.trajectory` over the development residual evaluator.

Run from the repository root, with the package importable (installed, or from the source tree):

    PYTHONPATH=python python3 examples/python/trajectory_seed.py

The seed problem: u' = iHu on Z with h(+-1) = 1, u(0) = delta_0, t = 1/10, and the degree-one candidate
V(s) = delta_0 + s (i/10)(delta_-1 + delta_1). The evaluator computes the residual V' - i t H V on the whole lattice
(including the sites +-2, outside the candidate's support), its energy E and the radius radius_gram = up(e0sq) +
up(E). At the detector site x = 1 this script prints the development amplitude disk (centre V(1, 1) = i/10, radius
R) and the probability interval [max(0, |c| - R)^2, min(1, |c| + R)^2], then a tolerance check.

DEVELOPMENT CALCULATION ONLY: reading R as a bound on ||u(t) - V(1)|| rests on the unproved global-residual
derivation RES-G (docs/dev/residual-evaluator-spec.md, appendix A); no Lean statement of this repository states it.
Nothing printed here is a proved bound, a certificate or a verdict. Exit code 0 if every number is as stated below.
"""
import sys
from fractions import Fraction

from oscint_cert import model as M
from oscint_cert import trajectory as T


def show(q):
    return str(q) if isinstance(q, Fraction) else repr(q)


def main():
    stencil = M.InfiniteStencil.of(1, [([1], "1", "0"), ([-1], "1", "0")])  # h of u' = iHu
    i_tenth = (0, Fraction(1, 10))  # the Gaussian rational i/10 as (re, im)
    request = T.build_request(stencil, "1/10", {0: 1}, {0: [1], -1: [0, i_tenth], 1: [0, i_tenth]}, digits=3)
    result = T.evaluate_trajectory(request, site=1, radius="gram",
                                   tolerance=T.Tolerance("probability-width", "1/100"))
    print("request bytes (oscint-residual-input/0):", request.to_bytes().decode("ascii").strip())
    print("input validity:", result.input_validity)
    print("calculation:", result.calculation)
    q = result.quantities
    print("residual_sq:", [show(x) for x in q.residual_sq], " E:", show(q.E),
          " residual_sites:", q.residual_sites, " exterior_sites:", q.exterior_sites)
    print(f"radius_gram: {show(q.radius_gram)}  radius_l1: {show(q.radius_l1)}  (digits {q.digits})")
    a = result.amplitude
    print(f"site {list(a.site)}: centre V(1,x) = {show(a.center[0])} + {show(a.center[1])} i, "
          f"|centre| in [{show(a.abs_lower)}, {show(a.abs_upper)}] (exact: {a.abs_exact}), radius {show(a.radius)}")
    print(f"development amplitude interval: [{show(a.amplitude_lower)}, {show(a.amplitude_upper)}]")
    print(f"development probability interval: [{show(a.probability_lower)}, {show(a.probability_upper)}]")
    c = result.tolerance
    print(f"tolerance ({c.kind} <= {show(c.requested)}): achieved {show(c.achieved)}, {c.outcome}")
    print("basis:", result.basis)
    expected = (q.residual_sq == (0, Fraction(3, 5000)) and q.E == Fraction(1, 5000) and q.exterior_sites == 2
                and q.radius_gram == Fraction(3, 200)
                and (a.probability_lower, a.probability_upper) == (Fraction(289, 40000), Fraction(529, 40000))
                and c.outcome == "met")
    return 0 if expected else 1


if __name__ == "__main__":
    sys.exit(main())
