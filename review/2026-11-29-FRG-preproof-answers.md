<!--
SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>

SPDX-License-Identifier: CC-BY-4.0
-->

# Batch FRG: answers to the blind pre-proof reviews (2026-11-29, session 18)

Written by the lead. Two referees from fresh contexts, both of the lead's model family, reviewed the four statements
after the freeze: stamp `stamps/20261129T022051Z-ef8ba3f62348` on ef8ba3f, pinned in cf9165d. The briefs are outside
the tree (privacy rule 19) and identified by SHA-256 in `docs/progress/2026-11-29-session18-log.md`. Their reports are
not reproduced; findings are in the lead's words. Isolation was by instruction (lessons 61): each referee was told
which repository files and which one scratch directory it could use. The tree was not written while either ran
(both launched 02:31:21Z at cf9165d; A ended 02:35:32Z, B 03:01:34Z, by the session's task records; the lead worked
in scratch only, and ran one `#check` probe through the session lock).

**Outcome: four FAITHFUL (referee A); four TRUE, no counterexample (referee B); no BLOCKER, no MAJOR. The statements
stand.** No Lean proof of any of the four exists at the time of these answers.

## 1. Referee A (fidelity)

HEAD cf9165d at start and end; `git diff --stat cf9165d` on the batch's files empty; the statement file (SHA-256
8f044e19…6067) and the sanity layer (47f0f327…3417) are the files the plant record names. One Lean probe file
through the session lock (all definitions and statements printed with explicit coercions and numeric types; the
iterate at 0, 2, 3 by `rfl`; the factorial cast; S = ∅); it exited 1 on one cosmetic `simp` example
(`hypercubeBox 0 = Set.univ`), every other check compiled. An independent floating-point script on three models of
its own (numpy; its version was not printed, a gap in this record).

Verdicts: FRG-E, FRG-N, FRG-T, FRG-K FAITHFUL. What its probe and computation settled: the orientation of `hopApply`,
of the generator `i H`, of `hopSymbol` and `hopKernel` agree with the prose and with each other at first order and in
the full Fourier computation; the LS instance reproduces the LS kernel; `(N+1).factorial` is the factorial of N+1 cast
to ℝ; no natural-number subtraction; t = 0 makes both sides of FRG-T zero; the sanity theorems all go through the
statement constants, and each planted copy differs from its unplanted copy by exactly the one recorded mutation.

| ID | Severity | Finding | Lead's answer |
|---|---|---|---|
| A1 | NIT | FRG-K's Hermitian hypothesis is not needed (plant K-b, prose item 2). | Noted; disclosed before the freeze. |
| A2 | MINOR | No plant flips the sign of `i` in the generator or in the Taylor sum, or shifts the iterate (`^[k] ↦ ^[k+1]`); by its argument each would be refuted at d = 0, h(0) = 1, N = 1, small t. | Accepted. Owed plants with compiled witnesses (as session 17's owed plants A-2 and L-i), to be run before the post-proof reviews. |
| A3 | MINOR | No plant changes `x − z` to `x + z` in `hopApply`; that mutation is the relabelling h̃(z) = h(−z), so FRG-E, FRG-N and FRG-T stay true and only FRG-K (and two conditional sanity theorems) would see it. | Accepted. Owed plant: a compiled witness against the mutated FRG-K (a complex hop in d = 1, where P(−k) ≠ P(k)). The mutation is a true weakening of nothing in E/N/T, which the record will say. |
| A4 | NIT | The orientations of n·k and z·k have no unconditional Lean witness; the registered control CK flips t only. Its own numerics: each single flip of t, n or z is off by at least 0.52 on complex models; the frozen orientation agrees to 2e−15. | Noted; the owed plant of A3 covers z; n is covered relative to the drafts (K-d). |
| A5 | NIT | Diffs of all 13 plant pairs confirm one mutation each. | Noted. |

## 2. Referee B (truth)

HEAD cf9165d. Python 3.13.18, mpmath 1.3.0, python-flint 0.9.0, as printed by the running process; its own scripts
from the Lean definitions (it did not read the project's numeric program). No Lean beyond read-only probes.

- FRG-T in ball arithmetic (Arb, 400 bits; 2400 for d = 0; 3000 for the smallest t): 10 392 comparisons on d = 0, 1,
  2, empty and zero hoppings, a magnetic phase, purely imaginary hops, the Laplacian, 40 random complex Hermitian
  hoppings, t up to ±15, N up to 60, sites up to 40 away; 0 certified violations; the 71 first undecided were decided
  at higher precision (240 of 240). At |t|M = 30, N up to 130 (where the bound is not trivial): 160 of 160 certified.
  FRG-N: the certified ball of ‖u(t)‖² − ‖f‖² contains 0 in every case.
- FRG-K by direct quadrature of the Lean integrand against the Taylor solution: largest difference 1.4e−27 (also on
  two non-Hermitian hoppings); the magnetic case pins the orientation (P(−k) ≠ P(k)); the Laplacian kernel equals LS's
  `schrodingerKernel` to 1e−31.
- The constant of FRG-T is sharp in d = 0 (ratio → 1 as t → 0).

| ID | Severity | Finding | Lead's answer |
|---|---|---|---|
| B-1 | — | All four TRUE; no counterexample at any edge. | — |
| B-2 | MINOR | `IsHermitianHopping` requires `S = −S` as sets, also where h vanishes: `S = {±e₁, 2e₁}` with `h(2e₁) = 0` gives a self-adjoint H but fails the hypothesis, so FRG-N, T, K do not apply as stated; harmless for truth (it only weakens the statements), users must symmetrise S or drop zero offsets. | Accepted as a finding against the prose: dated clarification FRG-a in `docs/statements.md` (a user symmetrises S by adding `−z` with h(−z) = conj h(z) = 0, which changes neither H nor M). Not a new statement. |
| B-3 | NIT | FRG-T uses the ℓ¹ mass M, not ‖H‖ = sup \|P\|; sharp only where they agree. | Noted; stated as "not sharp" in prose item 3. |
| B-4 | NIT | As A1. | Noted. |

Proofs may start after the stamp of these answers (`docs/lessons.md`, rule 1).
