<!--
SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>

SPDX-License-Identifier: CC-BY-4.0
-->

# Batch SPLX: answers to the blind pre-proof reviews (2026-11-30, session 20)

Written by the lead, in the lead's words (lessons 46). Two referees from fresh contexts, both of the lead's model
family, reviewed the frozen statements of batch SPLX (`OscInt/Statements/StationaryLeadingExtremum.lean`, SHA-256
0f2fd4ab…62f9; stamp `stamps/20261130T015014Z-4e8624a6180c`, pinned in the freeze commit dd717d3). Each was given the
commit dd717d3 and read its files with `git show dd717d3:<path>` only, so what it read could not change while it ran.
Referee A (fidelity; brief 63d40f66…2330) 02:15:07Z–02:28:34Z; referee B (truth and counterexamples; brief
c13f1209…2057) 02:15:08Z–04:34:57Z (their own records; the lead recomputed both brief digests). Neither wrote a proof,
neither wrote in the repository, neither ran Lean, and neither read a route file (`docs/proof-*`) or anything under
`review/` (their records). Referee B's record adds that it read only the three statement files its brief named (the batch's
file, the frozen definitions of SPL, the proved earlier bounds) and the rules of `docs/lessons.md`, and no numeric-check
code or output and no packet file; referee A, the fidelity referee, read in addition the batch's section of
`docs/statements.md`, the sanity layer and the plant record, as its brief asked. The lead verified referee B's scratch files against its
checksum list (17 files, all OK; list SHA-256 aa3ed95b…bee4c) before writing these answers.

**Outcome: SPLX-M, SPLX-V, SPLX-K and SPLX-B FAITHFUL (A) and TRUE (B); no BLOCKER, no MAJOR; seven MINOR (four of A,
three of B), none against the statements' content.** The two referees' independent high-precision values agree in
every printed digit: `x* = 1.62460061793240039661…`, `|κ(x*)| = 0.72197399899801734661…`, margins
`x* − a ≈ 6.81·10⁻¹³`, `b − x* ≈ 4.64·10⁻¹⁴`, `|κ(x*)| − L ≈ 7.35·10⁻¹⁵`, `U − |κ(x*)| ≈ 2.65·10⁻¹⁵`; next local
maximum `≈ 0.64282` at `≈ 3.809`. This is numerical evidence (VALIDATED by two independent computations), not a proof.

## 1. Referee A (statement fidelity)

Verdicts: SPLX-M, SPLX-V, SPLX-K and SPLX-B FAITHFUL. Evidence it cites, in the lead's words: every quantifier and its
order against the prose; the literals extracted from the committed file and checked in exact arithmetic (bracket width
`1/1374389534720 = 1/(5·2³⁸)`, `b` in lowest terms, the decimals of the prose correctly rounded, `U − L = 10⁻¹⁴`); its
own 60-digit computation of κ with the Fresnel primitive by two methods (agreeing to about `10⁻⁶⁰`); a scan of
`[0, 40]` (step 0.002, 128 local maxima, each refined) in which `x*` is the only maximiser; the identity SPL-I checked to
`10⁻²⁹` on four Gaussian data, so the kernel maximised is the remainder's; the case `x = 0` of the iff (both sides
false); `Real.rpow` at `−3/2` with `λ > 0`; `Integrable g₃` inside `SplAmplitude`, so `∫ ‖g₃‖` is the true L¹ norm;
the set of SPLX-B non-empty (7/8 and 360987/500000 are in it), bounded below and closed upwards, so `IsLeast` means
"the best constant"; the separate existentials of SPLX-V and SPLX-B harmless; no earlier statement implies SPLX-K; no
statement vacuous; no name collision. It also re-verified the plant record (189 checksums, the axioms of every
witness, every unplanted copy compiled).

| # | Finding (lead's words) | Severity | Answer |
|---|---|---|---|
| A1 | The dependence note of `docs/statements.md` item 4 and the STATUS rows are not compiled and are incomplete: SPLX-M alone also implies SPLX-B (with the proved SPL-S and SPL-A), and SPLX-B's explicit maximiser clause is redundant given SPL-A (plant B-f); only SPLX-B ∧ SPLX-V ⇒ SPLX-K is compiled. | MINOR | Agreed. Clarification SPLX-a in `docs/statements.md` states the dependences as they are (SPLX-M or SPLX-V each implies SPLX-B; SPLX-V implies SPLX-K; none compiled except the one the sanity layer names) and the redundancy of B's maximiser clause; the STATUS row of SPLX-B says "M or V". No statement changes. |
| A2 | The name `StationaryLeadingTightStatement` and the heading "sharp remainder, constant U" could be read as the best constant; U exceeds it by about 2.65·10⁻¹⁵ (numerically). | MINOR | Agreed; the frozen name stays (a frozen name never changes). Clarification SPLX-a says that U is an upper bound of the best constant, not the best constant, which SPLX-B is. |
| A3 | SPLX-B carries no number: the window of width 10⁻¹⁴ needs SPLX-V as well; the docstring of SPLX-B does not say so. | MINOR | Agreed; the frozen docstring stays. Clarification SPLX-a says it; the API annotation of SPLX-B already says "with SPLX-V". |
| A4 | The sanity layer's docstring says the planted copies are in the sanity agent's scratch directory; they are committed at `docs/replay/plants/2026-11-30-SPLX/`. | MINOR | Agreed; the docstring of `OscInt/Front/StationaryLeadingExtremumSanity.lean` (not a statement file) is corrected in the commit of these answers. |

Note of referee A (no severity): the margins are below what double precision can settle; a formal proof must enclose
`|κ|` and `G′` to that accuracy. Answer: the route does this in exact rational arithmetic; the exact check
(`numerics/results-splx-exact-checks-2026-11-30.txt`) passes and its control with the cap `U − 10⁻¹⁴` on the value cell
fails as it must.

## 2. Referee B (truth and counterexamples)

Verdicts: SPLX-M, SPLX-V, SPLX-K and SPLX-B TRUE; no counterexample. Environment: Python 3.13.18, mpmath 1.3.0, sympy
1.14.0 in a scratch virtual environment (it installed numpy and scipy, which the brief did not name, and uninstalled
them unused). Evidence, in the lead's words:
- κ built literally from the frozen definitions, with the Fresnel primitive by four independent methods (mpmath's
  Fresnel functions with the scaling derived and checked by sympy, the power series, quadrature, the erf form),
  agreeing to `10⁻⁴⁰` for `x ≤ 12`; the first three derivatives of κ₊ checked symbolically (residual 0) and by
  numerical differentiation.
- SPLX-M: the zeros of `½ d|κ|²/dx` on `(0, 25]` located on a grid of step `10⁻³` with a cell test (no hidden zero in a
  cell without a sign change, at most one in a cell with one, from sampled bounds of the derivatives; all 24,999 cells
  passed), and again by a second method at step `6.25·10⁻⁴` (same 50 maxima and 50 minima); 32 local maxima on
  `(0, 20]`, the global one at `x*`, the second `0.64281784792` at `3.80906`, then decreasing; on `[20, 200]` 197,999
  samples with maximum `0.6267802`; the tail `κ(x) = L₀/2 + e^{ix²/2}/x³ + O(x⁻⁵)` (`L₀ = fresnelLimit`) checked by two
  methods up to `x = 10⁶`, so `|κ| → √(2π)/4 ≈ 0.62666`; `κ(0) = 0`; oddness; `d²|κ|/dx² ≈ −0.4154` at `x*`;
  `½ d|κ|²/dx` is `+2.04·10⁻¹³` at `a` and `−1.39·10⁻¹⁴` at `b`.
- SPLX-V: `x*` and `|κ(x*)|` to 60 digits, four methods agreeing to between `10⁻⁵¹` and `10⁻⁸¹`; the margins above;
  the docstring arithmetic exact.
- SPLX-K: the ratio `ρ = |R| λ^{3/2}/‖g₃‖₁`, with `R` computed directly from the frozen `splRemainder`, on real and
  complex Gaussians (supremum `0.3311229771`, a closed form it derived), amplitudes vanishing at 0, three-component
  complex Gaussian mixtures (best `0.37239` after optimisation), and a near-extremal family (a narrow pair of bumps of
  `g₃` at `±x*` with a wide compensating pair at `±T`): `ρ = 0.5337, 0.6527, 0.7003, 0.7146, 0.7197` for
  `T = 10, 30, 100, 300, 1000`, below `|κ(x*)|` every time; scale invariance to 12 digits.
- SPLX-B: SPL-I with the frozen sign conventions matches the direct remainder (relative error at most `1.4·10⁻¹¹`;
  wrong conventions miss by 0.34 to 0.89); the near-extremal family continued through SPL-I approaches `|κ(x*)|` from
  below with deficit about `2.3/T` (`2.29·10⁻⁷` at `T = 10⁷`).
- Its own limits, stated by it: no interval arithmetic; the tail beyond 200 rests on an expansion checked at sample
  points; equality only at `±x*` inferred from gaps; SPL-I confirmed on about 20 amplitudes, none with a discontinuous
  `g₃`; the Lean modelling checked by reading.

| # | Finding (lead's words) | Severity | Answer |
|---|---|---|---|
| B1 | The margins are thin and lopsided: `b − x* ≈ 4.64·10⁻¹⁴` (6.4 % of the bracket), `½ d\|κ\|²/dx` at `b` about `−1.39·10⁻¹⁴`, `U − \|κ(x*)\| ≈ 2.65·10⁻¹⁵`; a certificate must resolve the derivative near `b` better than about `10⁻¹⁴` and `\|κ\|` near `x*` better than about `2.6·10⁻¹⁵`. The lower bound is easy (`\|κ\| > L` for `\|x − x*\| < 1.88·10⁻⁷`). A proof risk, not a doubt about truth. | MINOR | Agreed; the same as referee A's note. The route's enclosures are exact rationals: the derivative `G₁ = d\|κ\|²/dx` is enclosed in `[4.07, 4.11]·10⁻¹³` at `a` and in `[−2.98, −2.55]·10⁻¹⁴` at `b` (halved, each enclosure contains referee B's value of `½ d\|κ\|²/dx`), and the value cell passes at `U` and fails at `U − 10⁻¹⁴` (`numerics/results-splx-exact-checks-2026-11-30.txt`). The strict lower bound uses the midpoint `c` of the bracket (`x* − c ≈ 3.17·10⁻¹³`, far below `1.88·10⁻⁷`), inside the easy region. |
| B2 | The lower half of SPLX-B is reached only by slowly converging families (deficit about `2.3/T`): integrability of `g, g₁, g₂` forces the moments `∫ g₃ = ∫ t g₃ = ∫ t² g₃ = 0`, which rules out a single odd pair of bumps; a Lean proof needs a limiting family of the SPL-A type. Not a defect of the statements. | MINOR | Agreed. The route takes the lower bound from the proved SPL-A at `τ = x*` (the argument of `stationaryLeadingSharpness_of`), which is such a limiting family, proved for every `τ ≥ 0`; no new family is needed. |
| B3 | Its own process: a wrong asymptotic coefficient at first, a quadrature step that could skip a narrow bump (exposed by a failed scale-invariance check), and two constants parsed at 15 digits; all fixed and re-run, the reported outputs are after the fixes. | MINOR | Noted; no action on the repository. The class-level claims of SPLX-K and SPLX-B (all amplitudes of `SplAmplitude`, discontinuous `g₃` included) rest on the machine-checked SPL-I, SPL-S and SPL-A, not on referee B's samples. |

## 3. What these reviews do and do not establish

They establish, at the level of two blind readings and two independent numerical computations, that the four frozen
statements say what the prose says and are true; no statement is changed. They do not prove anything: the proofs are
owed, on the route that the lead writes after these answers are stamped (`docs/proof-SPLX.md`), with a route referee,
a full isolated replay and post-proof reviews. The reviewers are instances of the lead's model family, not humans or
other model families.

Process notes (also in `docs/progress/2026-11-30-session20-log.md`): the push gate of commit 62f6475 (`make push-gate
RUN=1`, which runs Lean for the axiom audit and the entry-point check) ran from 02:14:41Z, about thirty seconds before
the referees started, to about 02:25Z, and 62f6475 was pushed at 02:25:12Z, inside the review window. Neither changed
the working tree or the commit the referees read, and neither referee ran Lean, but rule 4 (freeze while referees
run) asks for no activity on the tree; a deviation of the lead, recorded.
