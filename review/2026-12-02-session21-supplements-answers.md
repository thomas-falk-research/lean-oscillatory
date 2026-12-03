<!--
SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>

SPDX-License-Identifier: CC-BY-4.0
-->

# Two private research supplements of 2026-12-02: intake and independent checks (session 21)

Written by the lead, in the lead's words (rule 19, lessons 46; owner decision 16 of 2026-12-01). The supplements are
private communications of the owner; neither they nor their scripts are in the repository or its history. This
record exists before any statement they concern is frozen (rule 2). Labels as in
`review/2026-12-02-session21-packet-answers.md`.

## 1. Provenance

| Item | Bytes | SHA-256 | Check |
|---|---|---|---|
| causal residual supplement (text) | 10 289 | 2be606f52ef3fe7cc0218f2ac6400d431c44bc5b2a7ca1b3c33d53c9e0625169 | computed at intake |
| its companion screen (Python) | 3 943 | 703207d2e408253012038816000b1413704af3db0fb9b8fd42c43a80035b9b7e | equals the value the supplement states |
| integer-witness screen for lattice components (Python) | not recorded | b2af74984242785b50a937be465395aef4630da55498dfa0c14f35e457b67fb2 | equals the value the owner states |

Classification: private (owner's communications; the text asks not to be committed). Technical content is used
only as the lead's own statements, derivations and tests. Both scripts are standard-library Python without file or
network access; each was read before it was run.

## 2. What was run

In scratch, Python 3.13.18, `python3 -I -B` and again with `-O`, output and errors captured separately
(2026-12-02, 20:57Z and 21:28Z): both scripts exit 0 in both modes with identical standard output and empty
standard error. The residual screen reports 5 explicit cases and 128 polynomial pairs and its wrong-order control
(true squared correction 25/576 against a reversed bound 1/360), equal to the receipt in the supplement. The lattice
screen reports 400 constructed models, 12 000 membership queries, 23 600 coset comparisons and 6 controls. VALIDATED
as reproductions; finite screens, not evidence for a theorem. The residual screen's scope is the zero generator
with real residuals in two dimensions.

## 3. Residual bounds: the lead's independent checks

Notation of the intake record of the packet (section 3): `P(q) = ‖r(q)‖²`, `Q(σ) = ‖ρ(σ)‖²`, `E(s) = ∫₀ˢ P`,
`D = ∫₀¹ Q`, `δ ≥ ‖e(0)‖`.

- Partial-time form (the lead's, 2026-12-02 20:05Z, before the supplement arrived): `‖e(s)‖ ≤ δ + √(s E(s))`.
- Weighted form (the lead's): `F = ∫₀¹ σ E(σ) dσ = Σ_i p_i/((i + 1)(i + 3)) ≤ E(1)/2` and
  `|⟨g, u(1)⟩ − C| ≤ √D (δ + √F)`.
- Cross-energy form (the supplement's): `J = ∫₀¹ Q(σ) E(σ) dσ = Σ_{i,j} p_i d_j/((i + 1)(i + j + 2))`,
  `0 ≤ J ≤ E(1) D`, and `|⟨g, u(1)⟩ − C| ≤ δ √D + √(J/2)`.

REDERIVED by the lead: both dual bounds follow from the partial-time bound and the pairing identity
`⟨g, u(1)⟩ − C = ∫₀¹ ⟨ρ, e⟩` by one more Cauchy–Schwarz step in `σ`: `∫ √Q (δ + √(σE(σ))) ≤ √D (δ + √F)`, and
`∫ √Q √σ √(E(σ)) ≤ √(∫σ) √(∫ Q E) = √(J/2)`. No two-dimensional integral is needed, so the formal route is judged
tractable and both inequalities are in the draft. By hand: for `r = 1 − q`, `ρ = σ` (zero generator): `E = D = 1/3`,
`F = 3/20`, `J/2 = 19/360`, the squared gap `25/576`, the reversed quantity `1/360`; for constant residuals
`D F = 1/3`, `J/2 = 1/4`, equal to the squared gap.

VALIDATED on the lattice model, which the screen does not cover (scratch script, exact rationals, true solution by
its Taylor series with a rigorous tail, complex coefficients, nonzero generator and initial mismatch, both signs of
`t`): 80 seeds for the partial-time and weighted forms (smallest `E(s)/E(1)` seen `4.8·10⁻⁵`), 120 seeds with the
cross-energy: every bound holds; `J + J_rev = E D` exactly; `J/2 < D F` on 76 seeds and `>` on 36, so neither
dominates; wrong centres violate the bound on some seeds, so the check can fail. Exploration, not the registered
test. The sensitivity inequality `∫₀¹ ‖e‖ ≤ δ + √(E/3)` was rederived (`∫(1 − q)² = 1/3`); it belongs to a later batch.

Draft of the statement file after reconciliation: version 3 (scratch; SHA-256 f92c3a24…57e3): RES-G with `E(s)`;
RES-D as the conjunction of the two bounds; RES-B unchanged. The sanity layer and plant record made for version 1
(SHA-256 b87c8ae1…fb6f8) are evidence about version 1. The numeric test program was revised for version 3 by its
author without being executed in any version (SHA-256 3c333590…8bf6); it is registered before its first run.

## 4. Lattice components: the lead's check

With verified `A = BC`, `B = AE`, `FB = I`, `F = W/m` (integer `W`, `m > 0`), `WB = mI`, `R = mI − BW`:
REDERIVED: `x = Bn` gives `Wx = mn` and `Rx = 0`; conversely `Rx = 0` gives `mx = B(Wx)`, and `Wx = mn` then gives
`x = Bn`; `RA = mBC − BmC = 0`, so a row of `R` with `(Rx)_i ≠ 0` is an exact annihilator witness; `WA = mC`, so a row
of `W` with `m ∤ (Wx)_i` is a modular witness with modulus `m`; by linearity `(Rx, Wx mod m)` is a complete coset key
for the lattice, valid for that basis witness only. Disposition: used in the design of batch LCOMP as the integer
form of its basis and witness statements; not a statement of the first proof batch unless it costs little.

## 5. Claims

Neither supplement claims novelty or performance; neither does this record. The reproductions are finite. Nothing
here is a theorem, a registered protocol, a certificate kind or an acceptance record.
