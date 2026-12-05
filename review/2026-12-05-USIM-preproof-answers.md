<!--
SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>

SPDX-License-Identifier: CC-BY-4.0
-->

# Batch USIM: answers to the blind pre-proof review (session 23, 2026-12-05)

Written by the lead, in the lead's words (rule 19, lessons 46). The referees' reports and briefs are not reproduced
here and are kept outside the tree. Subject: the frozen file `OscInt/Statements/UserSim.lean` (SHA-256
22a88539…6041), stamp `stamps/20261205T170834Z-299b747f7623` on 299b747, pins and freeze records in commit 1fda583,
read against the prose of `docs/statements.md`, "Batch USIM". No Lean proof of USER-SIM-1 exists, in the tree or in
scratch.

## Provenance

- Both referees are fresh-context agents of the lead's model family. They are not humans and not another model family.
- Each worked in its own detached clone of 1fda583, kept outside the tree, and had a file of the statement and its
  three definitions as Lean prints them, with numeric types and coercions shown (printed from the same statement bytes
  before the freeze; the SHA-256 is unchanged). Each was told to read the prose, the statement file, the frozen
  definitions it reuses, the sanity layer and the plant record. Each was told to run no Lean and to prove nothing
  towards the statement (rule 3). Neither saw the other's report.
- Referee A had the fidelity brief and referee B the truth and adversarial-numerics brief. Both were launched at
  17:09:53Z (first clock reading after the launch). From their own clock readings: referee A 17:09:55Z-17:12:22Z,
  referee B 17:09:57Z-17:15:16Z. Task records: A 215.5 s (16 tool calls), B 392.6 s (23 tool calls).
- Both clones were unmodified at the end (clean `git status`, HEAD 1fda583). Referee A's tool refused to write its
  report file in its work directory; its report reached the lead only as its final message, and the lead kept a
  summary of it outside the tree. Referee B wrote its report and scripts in its work directory.
- While they ran, the main checkout was not changed (HEAD 1fda583, clean); the push gate ran on it read-only.
- Interpreters: Python 3.13.18, standard library only (exact integers and `fractions.Fraction`; referee B used floats
  only in a non-rigorous quadrature cross-check).

## Verdicts

| Statement | Referee A (fidelity) | Referee B (truth, numerical refutation) |
|---|---|---|
| USER-SIM-1 | FAITHFUL | TRUE; every endpoint recomputed exactly |

Neither referee raised a BLOCKER or a MAJOR. Both verdicts are "proceed to proof".

## What the referees computed

- Each re-derived the endpoints from its own literal transcription of the frozen `gaussWalk`, `gaussTaylorNum`,
  `gaussMass` and `hopRadius`. Both got `A₈(−1) = 2917798169286576 + 4976296804995312 i`, the denominator
  `26453952000000000`, the mass `10/3` and the radius `4/55801305`, and both reproduced all six literals by outward
  rounding. Both confirmed that `N = 8` is the least degree that meets the width.
- Each computed the true value without the frozen Taylor polynomial. Referee A used an order-40 Taylor series written
  directly from the owner's formula for `H_phys`, with remainder about `4·10⁻⁶²`. Referee B used the Bessel/Fourier
  closed form bracketed in exact rationals, exact time-stepped propagation, a truncated chain with a tail bound and a
  floating quadrature. All agree on `u(1/5, −1) = 0.11029725092003277… + 0.18811166010494937… i` and
  `|u|² = 0.04755148022795667…`.
- Slack of the true value inside the statement: `7.29·10⁻⁸` and `7.21·10⁻⁸` on the real ends, `7.31·10⁻⁸` and
  `7.09·10⁻⁸` on the imaginary ends, `4.36·10⁻⁸` and `4.27·10⁻⁸` on the probability ends. Referee B: the smallest
  outward-rounding margin is `4.6·10⁻¹¹`, on the upper imaginary end. The true remainder of the degree-8 polynomial is
  at most `8.3·10⁻¹⁰`, so `r` over-bounds it about 75-fold. The exact operator norm `1/3 + √5 ≈ 2.569` is below
  `M′ = 10/3`.
- Referee A checked the reading against the frozen definitions, not the docstrings: `hopApply` puts `ψ_{n−1}` on the
  offset `+1`; the sign is flipped once and the time is not reversed; the generator is Hermitian and the diagonal sign
  is right; the datum, the detector and the time are as the owner gave them; no box, boundary or periodicity enters;
  the quantifiers are existence-and-uniqueness and "every solution"; the literals are real divisions in the right
  directions, with `Re` and `Im` not swapped and `|u|²` as `‖·‖ ^ 2` on `ℂ`. No sanity theorem proves the statement or
  either conjunct, and neither the statement file nor the sanity file contains `sorry`, `axiom` or `admit`.
- Referee A rejected six wrong readings by exact computation, among them the unflipped sign, the double reversal, the
  orientation alone and source and detector alone. Referee B rejected ten planted variants of its own, among them the
  sign of the datum, `h(0)` moved by `10⁻⁵`, the time moved by `10⁻⁶`, a non-Hermitian hopping and two conclusion-side
  tightenings, and it reproduced every row of the prose's two lists, including which clauses reject each row.

## Findings and answers

Severities are as each referee gave them. The statement file, header included, is frozen and is not edited for any
of them (rule 11). Findings against the prose are answered by the dated clarification in `docs/statements.md`
("Batch USIM", "Clarifications of 2026-12-05").

| # | From | Severity | Finding, in the lead's words | Answer |
|---|---|---|---|---|
| 1 | A (MINOR), B (MINOR) | MINOR | The list of what the statement cannot see names the translation but not the reflections. Three combined variants give exactly the same amplitude: the orientation swapped together with source and detector swapped (for Hermitian `H`, `(e^{itHᵀ})_{yx} = (e^{itH})_{xy}`); the orientation swapped with the detector at `−3` (the reflection about the source); and the mirror image of the whole problem (orientation swapped, datum `δ₊₂`, detector `+1`). Each part alone is rejected, so the lists suggest that orientation and placement are pinned separately, and they are not. | Accepted. The lead re-checked the three variants with HOP-E at `N = 12` (literal transcription, exact rationals): each degree-12 centre equals the base centre exactly, while the orientation alone and source and detector alone move it by `0.195`. The clarification lists them. The orientation, the datum and the detector are fixed by the Lean text and compiled in the sanity layer (`hopApply_phys`, `datum_source`, `datum_detector`); the blind spot is in what one amplitude can witness, not in the text. |
| 2 | B | MINOR | The prose gives examples of finite domains that the statement cannot tell apart from the infinite lattice, not the thresholds. Open boxes `[lo, hi]` satisfy every clause exactly when they contain `[−4, 1]` (6 sites); periodic rings satisfy them exactly from 8 sites on, and rings of 2 to 7 sites are rejected. | Accepted. The lead re-checked with the finite-matrix enclosure of the plant record over every box with `lo` from `−10` to `−2` and `hi` from `−1` to `7` (49 of 81 boxes satisfy the statement, exactly those containing `[−4, 1]`), and over rings of 2 to 12 sites. The clarification states the thresholds. |
| 3 | A | NOTE | The plant record names a second, HOP-E check for every row, but in the rows `t0`, `conj` and `swapReIm` the HOP-E column repeats the oracle's verdict; no separate HOP-E computation was made there. | Accepted. The lead has now computed the HOP-E column for these three rows (HOP-E at `N = 12` on the unmutated model, exact rationals; scratch): the same verdicts and the same rejecting clauses as the oracle (`t0` by all three, `conj` by the imaginary clause, `swapReIm` by the real and imaginary clauses). The plant record is not edited; the clarification says this. |
| 4 | A | NOTE | The prose says that the conjugation is rejected by the real and imaginary clauses. The table shows that the imaginary clause alone rejects it, which is expected, since conjugation leaves the real part unchanged. | Accepted; corrected in the clarification. |
| 5 | B | NOTE | The datum `−δ₋₂` and a unit-phase datum `((3 + 4i)/5) δ₋₂` are rejected only by the real and imaginary clauses, never by the probability clause. | Accepted. The lead re-checked both by linearity on the HOP-E box at `N = 12`: each is rejected by the real and imaginary clauses only. Stated in the clarification, with the other phase-type mutations. |
| 6 | B | NOTE | Very small model changes are invisible: about `10⁻⁸` in `h(0)` or in an added hopping to `±2`, or `10⁻⁹` in the time. Changes of `10⁻⁵`, `10⁻³` and `10⁻⁶` are rejected. | Noted. The statement claims one amplitude to about `7·10⁻⁸` and no more. |
| 7 | A | NOTE | Uniqueness ranges over curves `ℝ → ℓ²` with an ℓ²-norm derivative at every real time (batch FRG's solution notion). | Noted. This is the notion of every FRG statement, and the natural one for a bounded generator. |
| 8 | B | NOTE | The brief placed `IsFiniteRangeSolution` and `hopApply` in `FiniteRangePropagation.lean`; they are in `OscInt/Statements/FiniteRange.lean`, which the referee read. | Accepted as a slip of the lead's brief. The statement file's header names the definitions by batch, not by file, and is right. |

## Outcome

The statement stands as frozen. The proof is an instance of HOP-E at `N = 8` (`OscInt.API.hopEntry`) for these data,
followed by exact arithmetic and the comparison of the rounded ends, on the pattern of batch SIM. Next come the stamp of
these answers, then the route and blueprint with a route referee, then the proof.
