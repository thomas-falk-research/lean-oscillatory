/-
Copyright (c) 2026 Thomas Falk III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Falk III
SPDX-License-Identifier: Apache-2.0
-/
import Blueprint.FiniteRangeCone
import OscInt.Front.FiniteRangeConeSanity
import OscInt.Front.FiniteRangeDeriv
import OscInt.Front.LatticeGroupConv

/-!
# Batch CONE: the assembly (by an agent, on the lead's route) of the five statements from the blueprint parts (route `docs/proof-CONE.md`)

No part of `Blueprint/FiniteRangeCone.lean` is proved here. Used as proved: the batch-FRG parts (`opFacts`,
`expSolutionFacts`, `uniqueFacts`, `powFacts`, `solution_hasDerivAt`), FRG-E (`OscInt.API.finiteRangeExistsUnique`),
batch LS's coordinate series of the exponential (`exp_coordinate_series`, generic in the operator), and from the
sanity layer of this batch the facts about the definitions (`coneWeight_zero`, `coneWeight_neg`, `coneWeight_pos`,
`coneRate_nonneg`, `coneRate_le_gaussRate`), from the sanity layer of batch PRP `norm_single_one`, and the two
derivations compiled before the freeze (`tail_of_weighted`, `amplitude_of_weighted`).
-/

namespace OscInt.FiniteRangeConeAux

open OscInt.Statements OscInt.Blueprint.FiniteRange OscInt.Blueprint.FiniteRangeCone OscInt.FiniteRangeAux
  OscInt.API.FiniteRangePropagationSanity OscInt.API.FiniteRangeConeSanity

/-- The coordinates of every solution are the sum of the exponential series, for every hopping (no Hermitian
hypothesis): `u(t, x) = Σ_k (it)^k/k! (H^k f)(x)`. From F-op, F-exp, F-unique, F-pow and `exp_coordinate_series`. -/
theorem solution_coordinate_series (d : ℕ) (S : Finset (Fin d → ℤ)) (h : (Fin d → ℤ) → ℂ) (f : LatticeL2 d)
    (u : ℝ → LatticeL2 d) (hu : IsFiniteRangeSolution d S h f u) (t : ℝ) (x : Fin d → ℤ) :
    HasSum (fun k : ℕ => (Complex.I * t) ^ k / (k.factorial : ℂ) * (hopApply d S h)^[k] (fun s => f s) x)
      (u t x) := by
  obtain ⟨A, hA, -⟩ := opFacts d S h
  have heq : u t x = NormedSpace.exp (t • (Complex.I • A)) f x := by
    rw [uniqueFacts d S h f u _ hu (expSolutionFacts d S h A hA f)]
  have hs := OscInt.LatticeConvAux.exp_coordinate_series d A f t x
  rw [heq]
  convert hs using 2 with k
  rw [OscInt.LatticeConvAux.seriesCoefficient, powFacts d S h A hA k f x]

/-- The solution of the conjugated hopping with the same unit datum is the weighted solution, site by site:
`v(t, x) = w_q(x − y) u(t, x)` (K1 termwise in the two series; `w_q(0) = 1` at the datum). -/
theorem weighted_identification (hC : ConjugationFacts) (d : ℕ) (S : Finset (Fin d → ℤ)) (h : (Fin d → ℤ) → ℂ)
    (q : Fin d → ℝ) (hq : ∀ j, 0 < q j) (y : Fin d → ℤ) (u v : ℝ → LatticeL2 d)
    (hu : IsFiniteRangeSolution d S h (lp.single 2 y 1) u)
    (hv : IsFiniteRangeSolution d S (coneHopping d h q) (lp.single 2 y 1) v) (t : ℝ) (x : Fin d → ℤ) :
    v t x = ((coneWeight d q (x - y) : ℝ) : ℂ) * u t x := by
  have h1 := solution_coordinate_series d S h _ u hu t x
  have h2 := solution_coordinate_series d S (coneHopping d h q) _ v hv t x
  have hδ : (fun s => (lp.single 2 y (1 : ℂ) : LatticeL2 d) s) =
      fun s => ((coneWeight d q (s - y) : ℝ) : ℂ) * (lp.single 2 y (1 : ℂ) : LatticeL2 d) s := by
    funext s
    by_cases hs : s = y
    · subst hs
      rw [sub_self, coneWeight_zero, Complex.ofReal_one, one_mul]
    · rw [lp.single_apply, Pi.single_apply]
      simp [hs]
  rw [hδ] at h2
  simp only [hC d S h q hq y] at h2
  refine h2.unique ?_
  convert h1.mul_left ((coneWeight d q (x - y) : ℝ) : ℂ) using 2 with k
  ring

/-- For a Hermitian `h`, the defect sum of the conjugated hopping is `2 B_q`. -/
theorem defect_sum_coneHopping (d : ℕ) (S : Finset (Fin d → ℤ)) (h : (Fin d → ℤ) → ℂ)
    (hh : IsHermitianHopping d S h) (q : Fin d → ℝ) :
    ∑ z ∈ S, ‖coneHopping d h q z - (starRingEnd ℂ) (coneHopping d h q (-z))‖ = 2 * coneRate d S h q := by
  rw [coneRate, mul_div_cancel₀ _ (two_ne_zero' ℝ)]
  refine Finset.sum_congr rfl fun z hz => ?_
  rw [coneHopping, coneHopping, (hh z hz).2, coneWeight_neg, map_mul, Complex.conj_conj, Complex.conj_ofReal,
    ← mul_sub, ← Complex.ofReal_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs]

/-- **CONE-W** from K1, K2 and K3. -/
theorem coneWeighted_of (hC : ConjugationFacts) (hD : DefectFacts) (hG : GrowthFacts) : ConeWeightedStatement := by
  intro d S h hh q hq y u hu t
  obtain ⟨v, hv, -⟩ := OscInt.API.finiteRangeExistsUnique d S (coneHopping d h q) (lp.single 2 y 1)
  obtain ⟨A, hA, -⟩ := opFacts d S (coneHopping d h q)
  have hdef : ∀ φ : LatticeL2 d, ‖inner ℂ φ (A φ) - inner ℂ (A φ) φ‖ ≤ 2 * coneRate d S h q * ‖φ‖ ^ 2 :=
    fun φ => by
      rw [← defect_sum_coneHopping d S h hh q]
      exact hD d S (coneHopping d h q) (fun z hz => (hh z hz).1) A hA φ
  have hgrow := hG d A (coneRate d S h q) hdef v
    (solution_hasDerivAt d S (coneHopping d h q) A hA _ v hv) t
  rw [hv.1, norm_single_one, one_pow, mul_one] at hgrow
  have hsum := lp.hasSum_norm (p := 2) (by norm_num) (v t)
  have hterm : ∀ x : Fin d → ℤ, coneWeight d q (x - y) ^ 2 * ‖u t x‖ ^ 2 = ‖v t x‖ ^ 2 := fun x => by
    rw [weighted_identification hC d S h q hq y u v hu hv t x, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      mul_pow, sq_abs]
  have hs2 : HasSum (fun x : Fin d → ℤ => coneWeight d q (x - y) ^ 2 * ‖u t x‖ ^ 2) (‖v t‖ ^ 2) := by
    simp only [hterm]
    simpa using hsum
  exact ⟨hs2.summable, hs2.tsum_eq.le.trans hgrow⟩

/-- **CONE-T** from K1, K2 and K3 (CONE-W, then the derivation of the sanity layer with the proved FRG-N). -/
theorem coneTail_of (hC : ConjugationFacts) (hD : DefectFacts) (hG : GrowthFacts) : ConeTailStatement :=
  tail_of_weighted (coneWeighted_of hC hD hG)

/-- **CONE-A** from K1, K2 and K3 (CONE-W, then the derivation of the sanity layer with the proved FRG-N). -/
theorem coneAmplitude_of (hC : ConjugationFacts) (hD : DefectFacts) (hG : GrowthFacts) : ConeAmplitudeStatement :=
  amplitude_of_weighted (coneWeighted_of hC hD hG)

/-- **CONE-X** is K4. -/
theorem coneExp_of (hX : ExpMajorantFacts) : ConeExpStatement := hX

/-- CONE-E from CONE-T, CONE-A and CONE-X: FRG-E, `B_q ≤ B′_q`, monotonicity of `exp`, and CONE-X at `2|t| B′_q`
and at `|t| B′_q` (whose hypothesis follows from the given one, `B′_q ≥ 0`). -/
theorem hopTail_of_statements (hT : ConeTailStatement) (hA : ConeAmplitudeStatement) (hX : ConeExpStatement) :
    HopTailStatement := by
  intro d S h c D _ hc hh q hq y t n j hj
  have hB := coneRate_le_gaussRate d S h c D hc q
  have hB0 : 0 ≤ coneGaussRate d S c D q := (coneRate_nonneg d S h q).trans hB
  have ht0 := abs_nonneg t
  have h2 : (0 : ℝ) < 2 ^ j := by positivity
  have e2 : Real.exp (2 * |t| * coneRate d S h q) ≤ coneExpMajorant (2 * |t| * coneGaussRate d S c D q) n j :=
    (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hB (by positivity))).trans
      (hX _ n j (by positivity) hj)
  have hj1 : |t| * coneGaussRate d S c D q / 2 ^ j < (n : ℝ) + 2 :=
    lt_of_le_of_lt (div_le_div_of_nonneg_right (by nlinarith [mul_nonneg ht0 hB0]) h2.le) hj
  have e1 : Real.exp (|t| * coneRate d S h q) ≤ coneExpMajorant (|t| * coneGaussRate d S c D q) n j :=
    (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hB ht0)).trans (hX _ n j (by positivity) hj1)
  refine ⟨OscInt.API.finiteRangeExistsUnique d S h _, fun u hu => ⟨fun Q hQ => ?_, fun x => ?_⟩⟩
  · obtain ⟨hs, hle⟩ := hT d S h hh q hq y u hu t Q hQ
    exact ⟨hs, hle.trans (min_le_min le_rfl (div_le_div_of_nonneg_right e2 (by positivity)))⟩
  · exact (hA d S h hh q hq y u hu t x).trans
      (min_le_min le_rfl (div_le_div_of_nonneg_right e1 (coneWeight_pos d q hq (x - y)).le))

/-- **CONE-E** from K1, K2, K3 and K4. -/
theorem hopTail_of (hC : ConjugationFacts) (hD : DefectFacts) (hG : GrowthFacts) (hX : ExpMajorantFacts) :
    HopTailStatement :=
  hopTail_of_statements (coneTail_of hC hD hG) (coneAmplitude_of hC hD hG) hX

end OscInt.FiniteRangeConeAux
