<!--
SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>

SPDX-License-Identifier: CC-BY-4.0
-->

# Proof route of batch USIM (USER-SIM-1)

Written after the blind pre-proof review (answers `review/2026-12-05-USIM-preproof-answers.md`, in the manifest of
stamp `stamps/20261205T175339Z-195a9dc214b1`). The blueprint `Blueprint/UserSim.lean` states each part as a proposition, and the
assembly `OscInt/Front/UserSimAssembly.lean` derives the frozen statement from them and from the proved HOP-E
(`OscInt.API.hopEntry`). Both compile before any part is proved. Every Mathlib name below was `#check`ed at the pin
and is listed in `MathlibNames.lean` (section "Batch USIM"). There is no new mathematics: the statement is HOP-E at one
set of data, followed by exact arithmetic and the comparison of the rounded ends (`docs/statements.md`, "Batch USIM").

Notation. `S = userSimOffsets = {−1, 0, +1}`. `h = fun z => −userSimPhysHopping z`. `c = usimC` (Gaussian integers):
`c(0) = −2`, `c(+1) = 6 − 3i`, `c(−1) = 6 + 3i`, `0` elsewhere. `D = 6`, `a = 1`, `b = 5`, `y = fun _ => −2`,
`x = fun _ => −1`, `N = 8`. HOP-E's datum `lp.single 2 y 1` is the frozen datum, and its time
`((1 : ℤ) : ℝ) / ((5 : ℕ) : ℝ)` equals the frozen `1/5` (`norm_num`).

## 1. Plan

| Part | Proposition (`Blueprint/UserSim.lean`) | Content | Method |
|---|---|---|---|
| U1 | `UsimDataFacts` | `IsHermitianHopping 1 S h`; `h z = toComplex (c z) / ((6 : ℕ) : ℂ)` on `S` | Hermiticity is the sanity layer's `gen_hermitian`; the three values by `simp` with the sanity lemmas `phys_*`, `GaussianInt.toComplex_def'` and `ring` |
| U2 | `UsimNumeratorFacts` | `gaussTaylorNum 1 S c 6 1 5 y 8 x = ⟨2917798169286576, 4976296804995312⟩` | `decide` (kernel evaluation of the frozen recurrence) |
| U3 | `UsimMassFacts` | `gaussMass 1 S c 6 = 10/3` | `decide` on the integer sum `20`, then `norm_num` |
| U4 | `UsimArithmeticFacts` | for every `w : ℂ`, the first two HOP-E clauses at the explicit `P` and `r` give the six clauses of the statement | see section 2 |
| A | assembly (compiled) | `hopEntry_usim`: HOP-E at the data with U1, U3 and the time rewritten; `userSimOne_of` rewrites the numerator by U2 and applies U4 | |

## 2. Part U4 (arithmetic)

`P = toComplex ⟨A, B⟩ / ((5 · 6)^8 · 8!)` with `A = 2917798169286576` and `B = 4976296804995312`. The denominator is a
positive natural number cast to `ℂ`, so `P.re = A/26453952000000000 = 60787461860137/551124000000000` and
`P.im = B/26453952000000000 = 103672850104069/551124000000000`. The radius is
`r = hopRadius (10/3) (((1 : ℤ) : ℝ) / ((5 : ℕ) : ℝ)) 8 = (2/3)⁹/9! = 4/55801305`.

- Real and imaginary clauses. `|w.re − P.re| ≤ r` gives `P.re − r ≤ w.re ≤ P.re + r` (`abs_sub_le_iff`), and the outward rounding gives
  `110297178/10⁹ ≤ P.re − r` and `P.re + r ≤ 110297323/10⁹` (`norm_num` on rationals). The same holds for the
  imaginary part with `188111587/10⁹` and `188111731/10⁹`.
- Probability clauses. `‖w‖² = w.re · w.re + w.im · w.im` (`Complex.sq_norm`, `Complex.normSq_apply`). Both lower ends are
  positive, so `0 < lo ≤ w.re ≤ hi` gives `lo² ≤ w.re² ≤ hi²` (`mul_le_mul` with the nonnegativity of the lower
  end; `pow_le_pow_left₀` for the square form), and the same for the imaginary part. The sums of the squares of the ends are
  compared with `475514366/10¹⁰` and `475515229/10¹⁰` by `norm_num`.
- HOP-E's clauses three to six (the modulus and the squared modulus from `‖P‖ ± r`) are not used. The statement's
  probability ends come from the rectangle, not from `‖P‖`, which is irrational here.

## 3. Costs and risks

- `decide` at `N = 8` with three offsets. The recurrence `gaussWalk` is not memoised: `gaussTaylorNum` calls
  `gaussWalk` at every `k ≤ 8`, about `Σ 3^k ≈ 10⁴` paths, on Gaussian integers below `10^17`. This is heavier than
  SIM's `N = 8` with two offsets (about `5·10²` paths). The order of attempts is: plain `decide`; then
  `decide +kernel` (kernel evaluation only, as elsewhere in the repository); then the walk values `W_k(x)` on the
  reachable sites as small lemmas, each by `decide`, with `gaussTaylorNum` unfolded and rewritten with them.
  `native_decide` is excluded.
- U4 asks `norm_num` for rationals with up to about 35 digits (the squares of the ends). This is exact arithmetic,
  and no difficulty is expected.
- `hopEntry`'s conclusion uses `let`. The assembly rewrites only closed subterms (the time, the mass, the numerator),
  never under a binder that captures them.

## 4. Order and records

The blueprint and the assembly were compiled on 2026-12-05 before any part was proved: `lake env lean` on the two
texts at the commit of the answers stamp, exit 0, and `lake build Blueprint.UserSim OscInt.Front.UserSimAssembly` in the
tree. `#print axioms` of `hopEntry_usim` and `userSimOne_of` gives `propext`, `Classical.choice` and `Quot.sound`. Next comes a route referee on this text, the blueprint and the assembly. Then the parts U1 to U4 and the
final theorem `OscInt.API.userSimOne` in a final module `OscInt.Front.UserSimFinal`.

## 5. Route referee (2026-12-05)

Route accepted, no BLOCKER and no MAJOR (answers `review/2026-12-05-USIM-route-answers.md`). Read with the text above.
Plain `decide` evaluates in the elaborator as well as in the kernel, and it closes U2 in about 36 s with no option
raised, so the fallback is not used. Had it been needed, each walk lemma would unfold one step and rewrite with the
previous level's values, including the zero values off the support. U3 uses `← Int.cast_sum`. In U4 the denominator
is a product of two casts; `P.re` and `P.im` are computed with `GaussianInt.toComplex_def'` and
`norm_num [Nat.factorial, Complex.div_re, Complex.div_im, Complex.normSq_apply]`. The numbers have 16 to 18 digits,
not 35. The time rewrite of the assembly also rewrites the time inside the radius, and U4 states the radius in the
cast form of the declared type.
