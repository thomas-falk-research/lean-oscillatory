<!--
SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>

SPDX-License-Identifier: CC-BY-4.0
-->

# Proof route of batch CONE (CONE-W, CONE-T, CONE-A, CONE-X, CONE-E)

Written after the blind pre-proof reviews (answers `review/2026-12-02-CONE-preproof-answers.md`, in the manifest of
stamp `stamps/20261202T180034Z-4ba28023dd56`). The blueprint `Blueprint/FiniteRangeCone.lean` states each part as a
proposition, and the assembly `OscInt/Front/FiniteRangeConeAssembly.lean` derives the five frozen statements from
them; both compile (`lake build Blueprint`, `lake build OscInt.API`), with no proof of any part, before any part is
assigned. Every Mathlib name below was `#check`ed at the pin with its full signature and is listed in
`MathlibNames.lean` (section "Batch CONE"; names listed there by earlier batches are marked "listed"). The route was
read by a route referee on 2026-12-02, after this text was written (section 7 has the outcome and corrects the
wording on `β < 0` in sections 3 and 4). Source of the statements: the external packet of 2026-11-30 (work package
WP-CONE); the argument is the classical one (conjugation by an exponential weight and an energy inequality for the
conjugated generator; `docs/statements.md`, "Batch CONE", prior art), written for this repository's definitions.

Notation (batches FRG, PRP, CONE). `H = hopApply d S h` on coordinate functions; `δ_y = lp.single 2 y 1`;
`w(z) = coneWeight d q z`; `B_q = coneRate d S h q`; `B′_q = coneGaussRate d S c D q`; `E_{n,j} = coneExpMajorant`;
`⟪a, b⟫` Mathlib's inner product, conjugate-linear in `a`. The **conjugated hopping** is
`h_q(z) = h(z) · w(z)` (`OscInt.Blueprint.FiniteRangeCone.coneHopping d h q`), a finite-range hopping on the same `S`,
not Hermitian in general; `H_q = hopApply d S h_q`. An operator "with the coordinate formula" of a hopping `g` is a
bounded `A` on `ℓ²(ℤ^d)` with `IsHopOp d S g A` (F-op of batch FRG gives one, with `‖A‖ ≤ hopMass d S g`).
Multiplication by the weight is unbounded on `ℓ²`; it is never formed as an operator: the weight meets the solution
only in coordinates, through series whose terms are finite sums.

## 1. Plan

| Part | Proposition (`Blueprint/FiniteRangeCone.lean`) | Content |
|---|---|---|
| K1 | `ConjugationFacts` | for positive `q`, every `y`, `g`, `k`, `x`: `(H_q^k (w(· − y) g))(x) = w(x − y) (H^k g)(x)` |
| K2 | `DefectFacts` | `S = −S`, any hopping `g`, any `A` with its coordinate formula: `\|⟪φ, Aφ⟫ − ⟪Aφ, φ⟫\| ≤ (Σ_{z∈S} \|g(z) − conj g(−z)\|) ‖φ‖²` |
| K3 | `GrowthFacts` | bounded `A` with `\|⟪φ, Aφ⟫ − ⟪Aφ, φ⟫\| ≤ 2β‖φ‖²` and a curve with `u′ = iAu`: `‖u(t)‖² ≤ exp(2\|t\|β) ‖u(0)‖²`, all real `t` |
| K4 | `ExpMajorantFacts` | CONE-X itself |
| A | assembly (compiled) | CONE-W from K1, K2, K3 and the proved FRG parts; CONE-T, CONE-A from CONE-W (sanity layer); CONE-X = K4; CONE-E from CONE-T, CONE-A, CONE-X, FRG-E and `B_q ≤ B′_q` |

Exact Lean statements: the blueprint file. Assembly theorems (namespace `OscInt.FiniteRangeConeAux`):
`coneWeighted_of (hC : ConjugationFacts) (hD : DefectFacts) (hG : GrowthFacts) : ConeWeightedStatement`,
`coneTail_of`, `coneAmplitude_of` (same hypotheses), `coneExp_of (hX : ExpMajorantFacts) : ConeExpStatement`,
`hopTail_of (hC) (hD) (hG) (hX : ExpMajorantFacts) : HopTailStatement`, and the intermediate
`hopTail_of_statements : ConeTailStatement → ConeAmplitudeStatement → ConeExpStatement → HopTailStatement`.

### Where this differs from the route first proposed

1. **The identification `v = w u` is not a part.** It was expected to be the riskiest step (a coordinate series for
   a non-Hermitian hopping). The repository already has it: `OscInt.LatticeConvAux.exp_coordinate_series` (batch LS)
   gives the coordinates of `exp(t · iA) f` as the sum of `(it)^k/k! (A^k f)(x)` for *any* bounded `A`, and F-exp,
   F-unique and F-pow of batch FRG hold for every hopping. So the assembly proves, with no new analysis,
   `solution_coordinate_series`: every solution of every hopping has `u(t, x) = Σ_k (it)^k/k! (H^k f)(x)`
   (`HasSum`). FRG-T is not used, and no tail estimate is needed.
2. **K1 needs no finite support.** `hopApply` is a finite sum over `S`, so the conjugation identity holds for every
   coordinate function `g`.
3. **The energy step is two parts** (K2: the algebra of the defect, with the adjoint taken on shifts; K3: a
   differential inequality for a bounded operator, free of hopping data). They can be proved in parallel, and K3 is
   reusable for any bounded generator. `β` is `B_q` exactly: for Hermitian `h` the defect sum of `h_q` is `2 B_q`
   (`defect_sum_coneHopping`, compiled in the assembly).
4. **No part for `B_q ≤ B′_q` or for the weight's multiplicativity.** Both are compiled in the sanity layer
   (`coneRate_le_gaussRate`, `coneWeight_add`, `coneWeight_neg`, `coneWeight_pos`, `coneWeight_zero`), as facts about
   the definitions; the assembly and K1 use them.

## 2. Existing lemmas of the repository (as printed by `#check`)

Batch FRG and LS (all proved; none has a Hermitian hypothesis unless said):
- `OscInt.FiniteRangeAux.opFacts : OpFacts`, i.e. `∀ d S h, ∃ A, IsHopOp d S h A ∧ ‖A‖ ≤ hopMass d S h`; the witness
  is `frgHopOperator d S h` (`frgHopOperator_isHopOp`, `frgHopOperator_norm_le`; `FiniteRangeOp.lean`).
- `OscInt.FiniteRangeAux.expSolutionFacts : ExpSolutionFacts`: for `IsHopOp d S h A`, the curve
  `t ↦ NormedSpace.exp (t • (Complex.I • A)) f` is a solution with datum `f` (`FiniteRangeExp.lean`). So the solution
  is the exponential of a bounded operator.
- `OscInt.FiniteRangeAux.uniqueFacts : UniqueFacts`: two solutions with the same datum are equal
  (`FiniteRangeUnique.lean`).
- `OscInt.FiniteRangeAux.powFacts : PowFacts`: `(A ^ k) g x = (hopApply d S h)^[k] (fun y => g y) x`
  (`FiniteRangePow.lean`).
- `OscInt.FiniteRangeAux.solution_hasDerivAt (d S h A) (hA : IsHopOp d S h A) (f u)
  (hu : IsFiniteRangeSolution d S h f u) (t : ℝ) : HasDerivAt u ((Complex.I • A) (u t)) t` (`FiniteRangeDeriv.lean`).
- `OscInt.LatticeConvAux.exp_coordinate_series (d) (A : LatticeL2 d →L[ℂ] LatticeL2 d) (f) (t : ℝ) (x) :
  HasSum (fun n => seriesCoefficient t n * (A ^ n) f x) (NormedSpace.exp (t • Complex.I • A) f x)`, with
  `seriesCoefficient t n = (Complex.I * t) ^ n / n.factorial` (`LatticeGroupConv.lean`).
- `OscInt.API.finiteRangeExistsUnique : FiniteRangeExistsUniqueStatement` (FRG-E, every hopping),
  `OscInt.API.finiteRangeNorm` (FRG-N, Hermitian; used inside the two sanity derivations).
- For K2: `OscInt.FiniteRangeAux.isHopOp_apply_eq_sum (d S h A) (hA) (g) : A g = ∑ z ∈ S, h z • shiftVector d (-z) g`,
  `inner_shiftVector_neg (d) (z) (g g') : inner ℂ (shiftVector d (-z) g) g' = inner ℂ g (shiftVector d z g')`
  (`FiniteRangeSymm.lean`), `OscInt.LatticeGroupAux.shiftVector_norm : ‖shiftVector d z g‖ = ‖g‖`,
  `shiftVector_apply : shiftVector d z g x = g (x + z)` (`LatticeGroupOp.lean`).
- For K3, as a model: `OscInt.FiniteRangeAux.inner_self_solution_hasDerivAt` (the derivative of `⟪u, u⟫` for a
  symmetric operator is `0`; its first two lines compute the derivative for any operator) and `normFacts`
  (`FiniteRangeNorm.lean`).
- Not used: `taylorFacts` and `TaylorAux.taylor_remainder_bound` need a bound `‖u(s)‖ ≤ C` for all `s ≥ 0`, which a
  non-Hermitian hopping does not have; item 1 above replaces them.

Sanity layer of this batch (`OscInt.API.FiniteRangeConeSanity`, compiled before the freeze):
`coneWeight_zero : coneWeight d q 0 = 1`; `coneWeight_add (d q) (hq : ∀ j, 0 < q j) (a b) :
coneWeight d q (a + b) = coneWeight d q a * coneWeight d q b`; `coneWeight_neg : coneWeight d q (-z) =
(coneWeight d q z)⁻¹` (every `q`); `coneWeight_pos`; `coneRate_nonneg`; `coneRate_le_gaussRate (d S h c D)
(hc : ∀ z ∈ S, h z = GaussianInt.toComplex (c z) / D) (q) : coneRate d S h q ≤ coneGaussRate d S c D q`;
`tail_of_weighted : ConeWeightedStatement → ConeTailStatement`; `amplitude_of_weighted : ConeWeightedStatement →
ConeAmplitudeStatement`; and `OscInt.API.FiniteRangePropagationSanity.norm_single_one : ‖lp.single 2 y 1‖ = 1`.

## 3. Mathematics per part

**K1 (conjugation).** One step: for every function `g` and site `x`,
`(H_q (w(· − y) g))(x) = Σ_{z∈S} h(z) w(z) · w(x − z − y) g(x − z) = w(x − y) Σ_{z∈S} h(z) g(x − z)`, since
`x − y = z + (x − z − y)` and `w(a + b) = w(a) w(b)` (`coneWeight_add`, which needs `q_j ≠ 0`: `zpow_add₀`). Then
induction on `k` with `Function.iterate_succ_apply'` (listed), the hypothesis used as an equality of functions.
Mathlib: `Finset.mul_sum` (listed), `Finset.sum_congr`, `Complex.ofReal_mul`. No analysis.

**K2 (defect).** Write `T_z = shiftVector d z` (`(T_z φ)(x) = φ(x + z)`, an isometry) and `A φ = Σ_{z∈S} g(z) T_{−z} φ`
(`isHopOp_apply_eq_sum`). Then `⟪φ, Aφ⟫ = Σ_z g(z) ⟪φ, T_{−z}φ⟫` (`inner_sum`, `inner_smul_right`; listed) and
`⟪Aφ, φ⟫ = Σ_z conj(g(z)) ⟪T_{−z}φ, φ⟫ = Σ_z conj(g(z)) ⟪φ, T_z φ⟫ = Σ_z conj(g(−z)) ⟪φ, T_{−z}φ⟫` (`sum_inner`,
`inner_smul_left`, `inner_shiftVector_neg`, and the reindexing `z ↦ −z` of `S = −S` by `Finset.sum_nbij'`; listed).
So the difference is `Σ_z (g(z) − conj g(−z)) ⟪φ, T_{−z}φ⟫` (`Finset.sum_sub_distrib`), and each inner product has
modulus at most `‖φ‖ ‖T_{−z}φ‖ = ‖φ‖²` (`norm_sum_le`, `norm_inner_le_norm`, `shiftVector_norm`; listed). The
hypothesis is only `∀ z ∈ S, −z ∈ S`; nothing is assumed about `g`.

**K3 (growth).** Let `N(t) = ⟪u(t), u(t)⟫` (complex). By `HasDerivAt.inner` (listed) and `u′ = iAu`,
`N′(t) = ⟪u, iAu⟫ + ⟪iAu, u⟫ = i (⟪u, Au⟫ − ⟪Au, u⟫) =: i X(t)` (`inner_smul_right`, `inner_smul_left`,
`Complex.conj_I`), as in `inner_self_solution_hasDerivAt`. `N(t) = ‖u(t)‖²` as a complex number
(`inner_self_eq_norm_sq_to_K`, listed), so the real function `φ(t) = ‖u(t)‖² = Re N(t)` has derivative `Re(i X(t))`
(`Complex.reCLM`, `ContinuousLinearMap.hasFDerivAt` and `HasFDerivAt.comp_hasDerivAt`, the last two listed), and
`|φ′(t)| ≤ |X(t)| ≤ 2β φ(t)` (`Complex.abs_re_le_norm`, listed; `norm_mul`, `Complex.norm_I`). Then, with no
reflection of the curve: `s ↦ φ(s) e^{−2βs}` has derivative `(φ′ − 2βφ) e^{−2βs} ≤ 0`, so it is antitone on `ℝ`
(`antitone_of_deriv_nonpos`), which at `0 ≤ t` gives `φ(t) ≤ e^{2βt} φ(0)`; and `s ↦ φ(s) e^{2βs}` has derivative
`(φ′ + 2βφ) e^{2βs} ≥ 0`, so it is monotone (`monotone_of_deriv_nonneg`), which at `t ≤ 0` gives
`φ(t) ≤ e^{−2βt} φ(0)`. Both are `e^{2|t|β} φ(0)` (`abs_of_nonneg`, `abs_of_nonpos`). Mathlib also: `HasDerivAt.mul`
(listed), `HasDerivAt.exp`, `HasDerivAt.const_mul`, `hasDerivAt_id`, `Real.exp_pos`, `Real.exp_neg`, `Real.exp_zero`.
The statement holds for every real `β` (for `β < 0` the hypothesis forces `u = 0`), so no sign hypothesis is stated.

**K4 (CONE-X).** Let `x₀ = x/2^j`, so `0 ≤ x₀ < n + 2` and `r = x₀/(n + 2) ∈ [0, 1)`. The series
`exp x₀ = Σ_k x₀^k/k!` (`Real.exp_eq_exp_ℝ` with `NormedSpace.expSeries_div_hasSum_exp`, listed, or
`NormedSpace.exp_eq_tsum_div`; summable by `Real.summable_pow_div_factorial`, listed) splits at `n + 1`
(`Summable.sum_add_tsum_nat_add`). For `m ≥ 0`, `(n + 1)! (n + 2)^m ≤ (n + 1 + m)!`
(`Nat.factorial_mul_pow_le_factorial` at `n + 1`), so `x₀^{m+n+1}/(m+n+1)! ≤ x₀^{n+1}/(n+1)! · r^m`, and the tail is
at most `x₀^{n+1}/(n+1)! · (1 − r)⁻¹` (`hasSum_geometric_of_lt_one`, listed; `HasSum.mul_left`; `hasSum_le` or
`Summable.tsum_le_tsum`; `summable_nat_add_iff`). Hence `exp x₀ ≤ Σ_{k≤n} x₀^k/k! + x₀^{n+1}/((n+1)! (1 − r))`, the
base of `E_{n,j}(x)`. Finally `exp x = exp(2^j x₀) = (exp x₀)^{2^j}` (`Real.exp_nat_mul`, `Nat.cast_pow`,
`mul_div_cancel₀`) and `pow_le_pow_left₀` (listed) with `0 ≤ exp x₀`. Real numbers only.

**Assembly (compiled).**
- `solution_coordinate_series` (every hopping `h`, datum `f`, solution `u`, `t`, `x`):
  `HasSum (fun k => (I t)^k/k! · (H^k f)(x)) (u t x)`. Proof: `A` from `opFacts`; `u = exp(· iA) f` by `uniqueFacts`
  and `expSolutionFacts`; `exp_coordinate_series`; `powFacts` termwise.
- `weighted_identification` (K1): if `u` solves the equation of `h` and `v` that of `h_q`, both with datum `δ_y`,
  then `v(t, x) = w(x − y) u(t, x)`. Proof: the two series; `δ_y = w(· − y) δ_y` as functions (`w(0) = 1`,
  `lp.single_apply`, `Pi.single_apply`; listed); K1 termwise; `HasSum.mul_left` and `HasSum.unique`.
- `defect_sum_coneHopping` (Hermitian `h`): `Σ_{z∈S} |h_q(z) − conj h_q(−z)| = 2 B_q`. Termwise:
  `conj(h(−z) w(−z)) = h(z) w(z)⁻¹` (`h(−z) = conj h(z)`, `coneWeight_neg`, `Complex.conj_conj`,
  `Complex.conj_ofReal`), and `|h(z) (w − w⁻¹)| = |h(z)| |w − w⁻¹|` (`Complex.norm_real`, `Real.norm_eq_abs`).
- `coneWeighted_of`: `v` from FRG-E for `h_q`; `A` from `opFacts` for `h_q`; K2 with `S = −S` from the Hermitian
  hypothesis and `defect_sum_coneHopping` give the hypothesis of K3 with `β = B_q`; K3 on `v`
  (`solution_hasDerivAt`) and `‖δ_y‖ = 1` give `‖v(t)‖² ≤ exp(2|t| B_q)`; `lp.hasSum_norm` (`p = 2`) gives
  `HasSum (|v(t, x)|²) ‖v(t)‖²`, and `w(x − y)² |u(t, x)|² = |v(t, x)|²` by the identification (`sq_abs`). Both
  conclusions of CONE-W follow (summability from the `HasSum`).
- `coneTail_of`, `coneAmplitude_of`: `tail_of_weighted`, `amplitude_of_weighted`.
- `hopTail_of_statements`: FRG-E; `B_q ≤ B′_q` and `0 ≤ B_q` so `0 ≤ B′_q`; `exp(2|t| B_q) ≤ exp(2|t| B′_q) ≤
  E_{n,j}(2|t| B′_q)` (`Real.exp_le_exp`, CONE-X with the given hypothesis); `|t| B′_q/2^j ≤ 2|t| B′_q/2^j < n + 2`, so
  `exp(|t| B_q) ≤ E_{n,j}(|t| B′_q)`; `min_le_min`, `div_le_div_of_nonneg_right` (`Q² ≥ 0`, `w > 0`). The hypothesis
  `0 < D` is not used (as the sanity layer found).

Usage shapes compiled in scratch on generic data (no statement of the batch involved): the real part of a
differentiable complex function of a real variable, `(Complex.reCLM.hasFDerivAt).comp_hasDerivAt t hN`; the series
`HasSum (fun k => x ^ k / k.factorial) (Real.exp x)` from `Real.exp_eq_exp_ℝ` and
`NormedSpace.expSeries_div_hasSum_exp x`; `Real.exp_nat_mul x (2 ^ j)`. One name first tried, `HasDerivAt.re`, does
not exist at the pin (the `reCLM` composition replaces it); `sum_add_tsum_nat_add` is `Summable.sum_add_tsum_nat_add`.

## 4. Edge cases

| Case | Where handled |
|---|---|
| `d = 0` | nothing special: `Fin 0 → ℤ` is one site, `w ≡ 1`, `h_q = h`, `B_q = 0`; K1–K3 are stated for every `d` |
| `S = ∅` | `H = H_q = 0`, sums over `S` are empty, `B_q = 0`; K2's bound is `0 ≤ 0`; solutions are constant |
| `t = 0` | K3 gives `‖u(0)‖² ≤ ‖u(0)‖²`; the series has the single term `k = 0`; equality in CONE-W |
| `t < 0` | K3 is stated with `\|t\|` and proved for both signs by the monotone function `φ(s) e^{2βs}`; no reflection of the solution (whose reflection solves the equation of `−h`) |
| `q ≡ 1` | `h_q = h`, defect sum `0`, K3 with `β = 0` is FRG-N as an inequality |
| `q_j ≤ 0` | excluded by the statements; K1 needs `q_j ≠ 0` (`zpow_add₀`), the positivity of `w` is used in CONE-A/E |
| onsite term `0 ∈ S` | `w(0) = 1` and `g(0) − conj g(−0) = h(0) − conj h(0) = 0` for Hermitian `h`: drops out of the defect |
| `S ≠ −S` in K2 | excluded by K2's hypothesis; in CONE-W it comes from `IsHermitianHopping` |
| `β < 0` in K3 | true (forces `u = 0`); not excluded |
| `x = 0`, `j = 0`, `n = 0` in K4 | `x₀ = 0`: both sides `1`; `n = 0`: the sum is the term `k = 0`, tail `x₀/(1 − x₀/2)` |
| `x₀ → n + 2` | `1 − r > 0` strictly by the hypothesis; at `x₀ = n + 2` Lean's `a/0 = 0` would break the bound (sanity: `bite_exp_hyp`) |
| `D` | irrelevant for CONE-W/T/A; in CONE-E it enters only through `h = c/D` on `S` in `coneRate_le_gaussRate`; `0 < D` unused |
| second use of CONE-X in CONE-E | `\|t\| B′_q/2^j < n + 2` follows from the given hypothesis because `\|t\| B′_q ≥ 0` |

## 5. Numerical checks of the interfaces

`numerics/review/cone_interface_checks.py` (standard library, exact rationals; `python3 -I`); result
`numerics/results-cone-interface-checks-2026-12-02.txt`: OVERALL PASS, every negative control failing as required.

| Line | Interface | Result |
|---|---|---|
| K1 | `H_q^k (w(· − y) g) = w(· − y) H^k g`, non-Hermitian random hoppings, random `g` and `g = δ_y`, `k ≤ 4`, `d = 1, 2` | 800 identities exact |
| K2a | `⟪φ, Aφ⟫ − ⟪Aφ, φ⟫ = ⟪φ, Dφ⟫`, `D` the hopping `g(z) − conj g(−z)`; real part `0` | 120 exact |
| K2b | K2's inequality (rational lower bound of the right side) | 120 cases, largest ratio² 0.61 |
| K2c | `\|h_q(z) − conj h_q(−z)\|² = \|h(z)\|² (w − w⁻¹)²` for Hermitian `h` (assembly, `defect_sum_coneHopping`) | 396 offsets exact |
| K3 | K3's conclusion on non-Hermitian hoppings, `t` of both signs, through Taylor polynomials with a rigorous `ℓ²` remainder | 54 cases |
| K4a | `(n+1)! (n+2)^m ≤ (n+1+m)!` | 549 exact |
| K4b | `Σ_{k≤80} x^k/k! ≤ E_{n,j}(x)` on a grid up to `x/2^j = n + 2 − 10⁻³/2^j` | 408 points exact |
| E | `\|c/D\|² ≤ ((\|Re c\| + \|Im c\|)/D)²` | 2000 exact |
| NC-K1, NC-K2, NC-K3, NC-K4 | `w⁻¹` in `h_q`; `conj g(z)` for `conj g(−z)`; `β/2` on `h(±1) = 1`, `q = 100`, `t = 1/50`; `n + 3` for `n + 2` | each FAILS, as required |

The statements themselves were tested before the freeze by the registered test `numerics/review/cone_checks.py`
(`docs/prereg/2026-11-30-CONE.md`). The checks above prove nothing.

## 6. What could go wrong

- **K3 is the riskiest part** (estimated 70–100 lines). The mathematics is short; the risk is plumbing: the real
  part of the complex derivative of `⟪u, u⟫`, and two monotonicity arguments with `deriv`. The shapes were compiled
  on generic data (section 3). Fallback 1: prove the two one-sided bounds by
  `image_le_of_deriv_right_le_deriv_boundary` (listed, used by batch FRG) on `[0, t]` for `φ` and for
  `s ↦ φ(−s)`. Fallback 2: differentiate `φ` directly as a real function through `HasDerivAt.norm_sq` (listed),
  which needs the real inner product structure on `ℓ²`; the agent checks the instance at the pin before using it.
  The statement of K3 does not change in either fallback.
- **K2's reindexing** over `S = −S` copies `symmFacts`; small risk (40–50 lines).
- **K4**: `Summable.sum_add_tsum_nat_add` shifts the index as `i + k`, so the tail term is `x₀^{m+(n+1)}/(m+(n+1))!`
  and `Nat.factorial_mul_pow_le_factorial` gives `(n+1)! (n+1+1)^m ≤ (n+1+m)!`: the casts `((n + 1 + 1 : ℕ) : ℝ) =
  (n : ℝ) + 2` and the order of the index sum need care (50–70 lines).
- **K1**: 25–35 lines; the only trap is the cast `((w : ℝ) : ℂ)` of a product.
- **The identification** (the step first thought riskiest) is compiled; it rests on uniqueness (F-unique), so it
  holds for every solution in the sense of `IsFiniteRangeSolution`, not only for the exponential.
- **Order.** CONE-T and CONE-A are obtained from CONE-W by derivations compiled before the freeze; this is disclosed
  in `docs/statements.md` (clarifications of 2026-12-02) and is not changed by this route.

## 7. Revision after the route referee

A route referee read this route, the blueprint and the assembly at commit `e1d2670` (2026-12-02), after the sentence
"has not been read by a route referee yet" at the top was written. It reported no BLOCKER and no MAJOR. Its findings
are recorded here; no statement of a part, of the assembly or of the batch was changed.

**NIT 1 (K3, `β < 0`).** Section 3 and the table of section 4 say that for `β < 0` the hypothesis "forces `u = 0`".
The accurate reading: for `β < 0` the hypothesis of K3 is unsatisfiable, because it is quantified over every vector
and `ℓ²(ℤ^d)` has a nonzero vector for every `d` (at `φ ≠ 0` it would give `0 ≤ 2β‖φ‖² < 0`). K3 is then vacuously
true. The proof needs no case split: it never divides by `β`.

**NIT 2 (K1, positivity).** K1 assumes `q_j > 0`; the identity only needs `q_j ≠ 0` (`zpow_add₀`). The stronger
hypothesis is the one of the frozen statements and of `coneWeight_add`, so the part is stated with it; nothing is lost.

**MINOR 1 to 3 (interface numerics, section 5).** All three are against `numerics/review/cone_interface_checks.py`,
not against the route. They are answered by revision 2 of that script; its result
`numerics/results-cone-interface-checks-2026-12-02-r2.txt` (run at commit `5ab8330`, which contains the script)
**supersedes** the first run `numerics/results-cone-interface-checks-2026-12-02.txt`, which is kept unchanged as a
record. Why the first run is superseded: its K3 line did not test K3, could pass without executing a case, and had no
tightness figure; its K2b line had no control; its K4b line compared the majorant with a lower bound of `exp`.

1. *K3.* Revision 1 tested the composite of K2 and K3 on hoppings, with `β` half the defect sum (an upper bound of
   the constant K3 is about, not the constant itself), counted a case whose certified lower bound of `‖u(t)‖` was not
   positive as a pass, had one control and printed no ratio. Revision 2 tests K3 alone, for complex `n × n` matrices
   `A` (an operator acting on finitely many sites) and `u′ = iAu`, with the tight constant `β = ‖A − A*‖/2`: families
   F1 `H + ic·Id` (`β = |c|`), F2 complex diagonal (`β = max |Im|`), F3 the two-site analogue `[[0, w], [1/w, 0]]`
   of the conjugated hopping (`β = |w − 1/w|/2`, not normal), where `β` is exact, and F4 random matrices (not
   normal) with the certified bound `β ≤ (tr K^16)^{1/16}/2`, `K = −i(A − A*)`, at most `n^{1/16}` above the tight
   value. Line K3h checks exactly that each `β` is admissible on random vectors and, for F1 to F3, attained on a
   stated vector. A case that cannot be executed fails the line. Controls: `exp(|t|β)` on the right (NC-K3a),
   `exp(2tβ)` without the absolute value (NC-K3b), the hypothesis weakened to `4β` (NC-K3c), the generator `A` in
   place of `iA` (NC-K3d). The composite of revision 1 is kept as line K2K3 with the same counting rule.
2. *K2b.* Revision 2 counts the cases executed (`φ ≠ 0`, positive defect sum), adds plane waves `ω^x`,
   `ω = (3 + 4i)/5`, on windows of length 40 and 200 with `g(1) = iωr`, `g(−1) = 0` (ratio `(L − 1)/L`), and the
   control NC-K2b: `0.8` times the defect sum must fail on them.
3. *K4b.* The partial sum `Σ_{k≤80} x^k/k!` is a lower bound of `exp x`, so "partial sum `≤ E`" did not test
   `exp x ≤ E`. Revision 2 checks `E_{n,j}(x) · P_K(−x) ≥ 1` exactly with `K = 301`, where
   `P_K(−x) = Σ_{k≤K} (−x)^k/k! ≤ exp(−x)` for odd `K ≥ x` (alternating series with decreasing terms) and
   `P_K(−x) > 0` is checked at every point, so `E ≥ 1/P_K(−x) ≥ exp x`. Control NC-K4c: the majorant without its tail
   term must fail. The upper bounds of `exp` used by K3 and K2K3 are of the same form, so they no longer rest on the
   inequality K4 is about.

Result of revision 2 (OVERALL PASS, 17 s; exact rationals, one-sided rational bounds of square roots and of `exp`):

| Line | Result |
|---|---|
| K1, K2a, K2c, K4a, E | unchanged: 800, 120, 396, 549, 2000 exact |
| K2b | 124 cases executed; largest ratio² 0.990025 |
| K3h | 260 admissibility checks exact; `β` attained exactly for 9 matrices (F1, F2, F3) |
| K3 | 95 cases, all executed; largest certified ratio F1 1.0000000000 (below 1; equality in exact arithmetic), F2 1.0000000000, F3 0.9999613772, F4 0.8272355184 |
| K2K3 | 54 cases, all executed; largest certified ratio 0.901383 |
| K4b | 408 points exact against `1/P_301(−x)`; smallest `E·P_301(−x) − 1` at `x > 0`: 3.6e-9 (`n = 5`, `j = 0`, `x = 7/16`) |
| NC-K1, NC-K2, NC-K2b, NC-K3a, NC-K3b, NC-K3c, NC-K3d, NC-K2K3, NC-K4, NC-K4c | each FAILS by a certified violation, as required (ratios: NC-K2b 1.4854, NC-K3a 1.284, NC-K3b 2.718, NC-K3c 1.027) |

The checks prove nothing. Finite matrices are an analogue of K3 (whose operator acts on `ℓ²(ℤ^d)`), not an instance
of its Lean text.

## 8. As compiled

Parts (each the exact blueprint type; namespace `OscInt.FiniteRangeConeAux`), all by the route of section 3:

| Part | File | Theorem | Note |
|---|---|---|---|
| K1 | `OscInt/Front/FiniteRangeConeConjugation.lean` | `conjugationFacts` | one step `hopApply_coneHopping_weighted`, then induction with `Function.iterate_succ_apply'` |
| K2 | `OscInt/Front/FiniteRangeConeDefect.lean` | `defectFacts` | `defect_eq_sum`: the defect as `Σ_{z∈S} (g(z) − conj g(−z)) ⟪φ, T_{−z}φ⟫` |
| K3 | `OscInt/Front/FiniteRangeConeGrowth.lean` | `growthFacts` | main route (no fallback): `norm_sq_hasDerivAt` through `Complex.reCLM`; one lemma for `‖u‖² e^{cs}` used at `c = ∓2β` |
| K4 | `OscInt/Front/FiniteRangeConeExpMajorant.lean` | `expMajorantFacts` | `exp_tail_term_le`, `exp_le_sum_add_geometric`; the tail is compared by `hasSum_le` |

Final theorems: `OscInt/Front/FiniteRangeConeFinal.lean` (`OscInt.API.coneWeighted`, `coneTail`, `coneAmplitude`,
`coneExp`, `hopTail`), registered in `StatementTypes.lean`. Names used beyond the list of section 3:
`HasDerivAt.congr_of_eventuallyEq`, `HasDerivAt.congr_deriv`, `div_le_div_of_nonneg_left`, `div_mul_div_comm`,
`mul_nonpos_of_nonpos_of_nonneg`.
