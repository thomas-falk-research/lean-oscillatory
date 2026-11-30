/-
Copyright (c) 2026 Thomas Falk III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Falk III
SPDX-License-Identifier: Apache-2.0
-/
import OscInt.Front.StationaryLeadingSharpFinal
import Blueprint.StationaryLeadingExtremum

/-!
# Batch SPLX, part X3: the 32-term enclosures of `E` and `F` on `[0, 4]`

Route `docs/proof-SPLX.md`, X3. The bound for `E` is SPL-N's `splnT_norm_E_sub_S` (`Complex.exp_bound'` with 32
terms, `‖iv²/2‖ = v²/2 ≤ 8`); `splxEpoly` is SPL-N's `splnT_S`. For `F = ∫₀ˣ E`, the polynomial integrates term by
term (`∫₀ˣ (iv²/2)ⁿ/n! dv = iⁿ x^{2n+1}/(2ⁿ n! (2n + 1))`, `integral_pow`), and the bound for `E` integrates to
`2 x⁶⁵/(2³² 32! 65)`.
-/

namespace OscInt.SPLXAux

open OscInt.Statements OscInt.Blueprint.StationaryLeading OscInt.Blueprint.SPLX OscInt.SPLNAux

/-- `splxEpoly` is SPL-N's 32-term polynomial `splnT_S`. -/
theorem splxS_Epoly_eq (x : ℝ) : splxEpoly x = splnT_S x := rfl

/-- One term: `(iv²/2)ⁿ/n! = iⁿ · v^{2n}/(2ⁿ n!)`. -/
theorem splxS_term_pt (n : ℕ) (v : ℝ) :
    (((v ^ 2 / 2 : ℝ) : ℂ) * Complex.I) ^ n / (n.factorial : ℂ) =
      Complex.I ^ n * ((v ^ (2 * n) / (2 ^ n * (n.factorial : ℝ)) : ℝ) : ℂ) := by
  have hf : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  push_cast
  rw [mul_pow, div_pow, ← pow_mul]
  field_simp

/-- One term integrated: `∫₀ˣ (iv²/2)ⁿ/n! dv = iⁿ x^{2n+1}/(2ⁿ n! (2n + 1))`. -/
theorem splxS_term_int (n : ℕ) (x : ℝ) :
    ∫ v in (0 : ℝ)..x, (((v ^ 2 / 2 : ℝ) : ℂ) * Complex.I) ^ n / (n.factorial : ℂ) =
      Complex.I ^ n * ((x ^ (2 * n + 1) / (2 ^ n * (n.factorial : ℝ) * (2 * n + 1)) : ℝ) : ℂ) := by
  simp_rw [splxS_term_pt]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal, intervalIntegral.integral_div,
    integral_pow]
  congr 2
  have hf : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  have h1 : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
  push_cast
  field_simp
  ring

/-- `Fpoly(x) = ∫₀ˣ Epoly`. -/
theorem splxS_Fpoly_eq (x : ℝ) : splxFpoly x = ∫ v in (0 : ℝ)..x, splxEpoly v := by
  unfold splxFpoly splxEpoly
  rw [intervalIntegral.integral_finsetSum]
  · exact Finset.sum_congr rfl fun n _ => (splxS_term_int n x).symm
  · intro n _
    exact Continuous.intervalIntegrable (by fun_prop) _ _

/-- The integrated bound: `∫₀ˣ 2 (v²/2)³²/32! dv = 2 x⁶⁵/(2³² 32! 65)`. -/
theorem splxS_bound_int (x : ℝ) :
    ∫ v in (0 : ℝ)..x, (v ^ 2 / 2) ^ 32 / ((32).factorial : ℝ) * 2 =
      2 * x ^ 65 / (2 ^ 32 * (Nat.factorial 32 : ℝ) * 65) := by
  have hpt : ∀ v : ℝ, (v ^ 2 / 2) ^ 32 / ((32).factorial : ℝ) * 2 =
      v ^ 64 * (2 / (2 ^ 32 * ((32).factorial : ℝ))) := by
    intro v; rw [div_pow, ← pow_mul]; ring
  simp_rw [hpt]
  rw [intervalIntegral.integral_mul_const, integral_pow]
  ring

/-- **X3** the 32-term enclosures of `E` and `F` for `0 ≤ x ≤ 4`. -/
theorem splxSeries : SplxSeriesFacts := by
  intro x hx0 hx4
  have hE : ∀ v : ℝ, |v| ≤ 4 → ‖fresnelE v - splxEpoly v‖ ≤ (v ^ 2 / 2) ^ 32 / ((32).factorial : ℝ) * 2 :=
    fun v hv => splnT_norm_E_sub_S v hv
  refine ⟨?_, ?_⟩
  · have h := hE x (by rw [abs_le]; constructor <;> linarith)
    calc _ ≤ _ := h
      _ = _ := by ring
  · have hF : fresnelPrim x - splxFpoly x = ∫ v in (0 : ℝ)..x, (fresnelE v - splxEpoly v) := by
      rw [splxS_Fpoly_eq, intervalIntegral.integral_sub]
      · rfl
      · exact Continuous.intervalIntegrable (by unfold fresnelE; fun_prop) _ _
      · exact Continuous.intervalIntegrable (by unfold splxEpoly; fun_prop) _ _
    rw [hF, ← splxS_bound_int]
    refine intervalIntegral.norm_integral_le_of_norm_le hx0 (Filter.Eventually.of_forall fun v hv => ?_)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    exact hE v (by rw [abs_le]; constructor <;> linarith [hv.1, hv.2])

end OscInt.SPLXAux
