# Tests before discovery runs

12 December 2026, Europe/Berlin. Scratch research, outside the Lean development.
For F the average of exp(i(t cos k + x k)) on [-π,π], use the exact Airy maximum b,
not a rounded surrogate. Probe for failure of the previous estimates at small order,
fractional endpoints and turning frequencies. Compare independently evaluated integrals
and extrema. Re-run the archived checks unchanged. Keep the prior material separate.

1. Can one solve for the least coefficient C in |F| ≤ b t^(-1/3) + C/t on the entire
positive axis for real x? Also test integer x and the late-time problem t ≥ 64.
A dense grid is discovery only. Require strict bounds on the omitted noncompact parts,
between all sample points, and near any tie. Require a second implementation for
the finite search. Preserve failures and distinguish analytical assumptions from arithmetic.
2. Obtain the missing lower limit of the optimized real correction, or disprove an
apparent limit. Seek a mechanism robust under moving the sampling lattice and compare
against actual finite-time integrals. Check for phase locking under sampling.
3. Build a reusable application and challenge it on equal accuracy and full end-to-end
costs. Report cold and amortized results, wall and CPU time, failures and crossover
cases. Interleave methods, use one low priority process and record host contention.
No speed record can be inferred from this machine. Check every numerical output
against an independent construction or rigorous enclosure, with adversarial inputs.
4. Distinguish references, deductions, experiments, priority and verification. Include
a raw reproducible packet. No Lean proof work, credential operations or publication.

