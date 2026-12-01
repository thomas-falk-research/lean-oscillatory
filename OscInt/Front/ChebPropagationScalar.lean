/-
Copyright (c) 2026 Thomas Falk III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Falk III
SPDX-License-Identifier: Apache-2.0
-/
import Blueprint.ChebPropagation
import OscInt.Front.FiniteRangeFinal
import OscInt.Front.FiniteRangePropagationDelta

/-! # Batch CHEB, part P1: CHEB-C implies CHEB-P (route `docs/proof-CHEB.md`)

The sharp scalar Taylor remainder `|e^{iy} − Σ_{j ≤ M} (iy)^j/j!| ≤ |y|^{M+1}/(M+1)!` is FRG-T at `d = 0`, `S = {0}`,
`h = 1`, datum `δ₀`, applied to the curve `t ↦ e^{it} • δ₀`, proved a solution here. With CHEB-C the truncated
series is the Chebyshev sum up to `M`; the coefficients vanish beyond `M`, so the difference to the sum up to `N` is
the tail over `(N, M]`, bounded termwise by `|Re c_n| + |Im c_n|` since `|T_n(x)| ≤ 1` on `[−1, 1]`.
-/

namespace OscInt.ChebPropagationAux

open OscInt.Statements OscInt.Blueprint.ChebPropagation

/-- The one-site hopping `h = 1` on `S = {0}` acts as the identity on coordinates. -/
theorem p1_hopApply_one (g : (Fin 0 → ℤ) → ℂ) : hopApply 0 {0} (fun _ => (1 : ℂ)) g = g := by
  funext x
  simp only [hopApply, Finset.sum_singleton, sub_zero, one_mul]

/-- The curve `t ↦ e^{it} • δ₀` solves `u′ = i H u`, `u(0) = δ₀` for `d = 0`, `S = {0}`, `h = 1`. -/
theorem p1_solution :
    IsFiniteRangeSolution 0 {0} (fun _ => (1 : ℂ)) (lp.single 2 (0 : Fin 0 → ℤ) 1)
      (fun t => Complex.exp (Complex.I * (t : ℂ)) • (lp.single 2 (0 : Fin 0 → ℤ) (1 : ℂ) : LatticeL2 0)) := by
  refine ⟨by simp, fun t => ⟨(Complex.exp (Complex.I * (t : ℂ)) * Complex.I) •
    (lp.single 2 (0 : Fin 0 → ℤ) (1 : ℂ) : LatticeL2 0), ?_, fun x => ?_⟩⟩
  · have h1 : HasDerivAt (fun s : ℝ => Complex.I * (s : ℂ)) Complex.I t := by
      simpa using ((hasDerivAt_id t).ofReal_comp).const_mul Complex.I
    exact h1.cexp.smul_const _
  · rw [p1_hopApply_one]
    simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    ring

/-- Sharp scalar Taylor remainder: `‖e^{iy} − Σ_{j ≤ M} (iy)^j/j!‖ ≤ |y|^{M+1}/(M+1)!`, from FRG-T at `d = 0`. -/
theorem p1_exp_taylor (y : ℝ) (M : ℕ) :
    ‖Complex.exp (Complex.I * (y : ℂ)) - ∑ j ∈ Finset.range (M + 1), (Complex.I * (y : ℂ)) ^ j / (j.factorial : ℂ)‖ ≤
      |y| ^ (M + 1) / ((M + 1).factorial : ℝ) := by
  have hherm : IsHermitianHopping 0 {0} (fun _ => (1 : ℂ)) := fun z _ => by simp
  have hT := OscInt.API.finiteRangeTaylor 0 {0} (fun _ => (1 : ℂ)) hherm (lp.single 2 (0 : Fin 0 → ℤ) 1) _
    p1_solution y M 0
  obtain ⟨hcoord, hnorm⟩ := OscInt.FiniteRangePropagationAux.P1.deltaFacts 0 0
  have hf0 : (lp.single 2 (0 : Fin 0 → ℤ) (1 : ℂ) : LatticeL2 0) 0 = 1 := by
    rw [congrFun hcoord 0]
    exact ite_eq_left rfl
  have hit : ∀ k : ℕ,
      (hopApply 0 {0} (fun _ => (1 : ℂ)))^[k] (fun z => (lp.single 2 (0 : Fin 0 → ℤ) (1 : ℂ) : LatticeL2 0) z) 0
        = 1 := by
    intro k
    have e : hopApply 0 {0} (fun _ => (1 : ℂ)) = id := funext p1_hopApply_one
    rw [e, Function.iterate_id, id]
    exact hf0
  have hmass : hopMass 0 {0} (fun _ => (1 : ℂ)) = 1 := by simp [hopMass]
  rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, hf0, hmass, mul_one, hnorm, mul_one, mul_one] at hT
  simp only [hit, mul_one] at hT
  exact hT

/-- The Chebyshev coefficients vanish beyond `M`. -/
theorem p1_chebCoeff_eq_zero (a : ℝ) {M n : ℕ} (hn : M < n) : chebCoeff a M n = 0 := by
  rw [chebCoeff, Finset.Icc_eq_empty (by omega), Finset.sum_empty]

/-- For a sequence vanishing beyond `M`, the sum up to `M` is the sum up to `N` plus the sum over `(N, M]`. -/
theorem p1_sum_split (g : ℕ → ℂ) (N M : ℕ) (hg : ∀ n, M < n → g n = 0) :
    ∑ n ∈ Finset.range (M + 1), g n = ∑ n ∈ Finset.range (N + 1), g n + ∑ n ∈ Finset.Ioc N M, g n := by
  rcases le_or_gt N M with hNM | hNM
  · rw [Finset.range_eq_Ico, Finset.range_eq_Ico, ← Finset.Ico_add_one_add_one_eq_Ioc,
      Finset.sum_Ico_consecutive g (Nat.zero_le _) (by omega)]
  · rw [Finset.Ioc_eq_empty (by omega), Finset.sum_empty, add_zero, Finset.range_eq_Ico, Finset.range_eq_Ico,
      ← Finset.sum_Ico_consecutive g (Nat.zero_le (M + 1)) (by omega : M + 1 ≤ N + 1)]
    rw [Finset.sum_eq_zero (s := Finset.Ico (M + 1) (N + 1)) (fun n hn => hg n (by simp at hn; omega)), add_zero]

/-- **P1** Given CHEB-C, CHEB-P: `|e^{iax} − Σ_{n ≤ N} c_n(a, M) T_n(x)| ≤ e_{N,M}(a)` for `|x| ≤ 1`. -/
theorem chebScalarFacts : OscInt.Blueprint.ChebPropagation.ChebScalarFacts := by
  intro hC a x hx N M
  set g : ℕ → ℂ := fun n => chebCoeff a M n * (((Polynomial.Chebyshev.T ℝ n).eval x : ℝ) : ℂ) with hg
  have hg0 : ∀ n, M < n → g n = 0 := fun n hn => by rw [hg]; simp only [p1_chebCoeff_eq_zero a hn, zero_mul]
  have hsplit := p1_sum_split g N M hg0
  have hser := (hC a x M).1
  have key : Complex.exp (Complex.I * ((a * x : ℝ) : ℂ)) - ∑ n ∈ Finset.range (N + 1), g n =
      (Complex.exp (Complex.I * ((a * x : ℝ) : ℂ)) -
          ∑ j ∈ Finset.range (M + 1), (Complex.I * ((a * x : ℝ) : ℂ)) ^ j / (j.factorial : ℂ)) +
        ∑ n ∈ Finset.Ioc N M, g n := by
    rw [hser, hsplit]
    ring
  rw [key]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (p1_exp_taylor (a * x) M).trans ?_
    refine div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) ?_ _) (Nat.cast_nonneg _)
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg a) hx
  · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)
    rw [hg]
    dsimp only
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc ‖chebCoeff a M n‖ * |(Polynomial.Chebyshev.T ℝ n).eval x|
        ≤ ‖chebCoeff a M n‖ * 1 :=
          mul_le_mul_of_nonneg_left (Polynomial.Chebyshev.abs_eval_T_real_le_one (n : ℤ) hx) (norm_nonneg _)
      _ ≤ |(chebCoeff a M n).re| + |(chebCoeff a M n).im| := by
          rw [mul_one]; exact Complex.norm_le_abs_re_add_abs_im _


end OscInt.ChebPropagationAux
