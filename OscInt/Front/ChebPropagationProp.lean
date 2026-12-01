/-
Copyright (c) 2026 Thomas Falk III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Falk III
SPDX-License-Identifier: Apache-2.0
-/
import Blueprint.ChebPropagation
import OscInt.Front.FiniteRangeFinal

/-! # Batch CHEB, part E1: C1, N1, N2 and N3 imply CHEB-E (route `docs/proof-CHEB.md`)

Gauge: `h(0)` is real, so `H = c₀ + H′` with `H′` the off-diagonal part on `S′ = S \ {0}`, and
`v(t) = e^{−itc₀} u(t)` solves the `S′` equation with datum `f`. F-taylor for the F-op operator `A′` of `S′`
(`‖A′‖ ≤ hopMass d S′ h ≤ R`) bounds `v(t)` minus its Taylor sum by `|tR|^{M+1}/(M+1)! ‖f‖`; since `A′ = R • 𝒮`
(coordinates; `h = 0` on `S′` when `R = 0`), C1 at `a = tR` turns that sum into `Σ_{n ≤ M} c_n T_n(𝒮) f`. The tail over
`(N, M]` is bounded by N3, coordinates are N2, and the unit factor `e^{itc₀}` restores `u(t)`.
-/

namespace OscInt.ChebPropagationAux

open OscInt.Statements OscInt.Blueprint.ChebPropagation

/-- For a sequence vanishing beyond `M`, the sum up to `M` is the sum up to `N` plus the sum over `(N, M]`. -/
theorem e1_sum_split {E : Type*} [AddCommMonoid E] (g : ℕ → E) (N M : ℕ) (hg : ∀ n, M < n → g n = 0) :
    ∑ n ∈ Finset.range (M + 1), g n = ∑ n ∈ Finset.range (N + 1), g n + ∑ n ∈ Finset.Ioc N M, g n := by
  rcases le_or_gt N M with hNM | hNM
  · rw [Finset.range_eq_Ico, Finset.range_eq_Ico, ← Finset.Ico_add_one_add_one_eq_Ioc,
      Finset.sum_Ico_consecutive g (Nat.zero_le _) (by omega)]
  · rw [Finset.Ioc_eq_empty (by omega), Finset.sum_empty, add_zero, Finset.range_eq_Ico, Finset.range_eq_Ico,
      ← Finset.sum_Ico_consecutive g (Nat.zero_le (M + 1)) (by omega : M + 1 ≤ N + 1)]
    rw [Finset.sum_eq_zero (s := Finset.Ico (M + 1) (N + 1)) (fun n hn => hg n (by simp at hn; omega)), add_zero]

/-- The Chebyshev coefficients vanish beyond `M`. -/
theorem e1_chebCoeff_eq_zero (a : ℝ) {M n : ℕ} (hn : M < n) : chebCoeff a M n = 0 := by
  rw [chebCoeff, Finset.Icc_eq_empty (by omega), Finset.sum_empty]

/-- A Hermitian hopping stays Hermitian on the off-diagonal offsets `S′ = S \ {0}`. -/
theorem e1_hermitian_filter {d : ℕ} {S : Finset (Fin d → ℤ)} {h : (Fin d → ℤ) → ℂ} (hH : IsHermitianHopping d S h) :
    IsHermitianHopping d (S.filter (· ≠ 0)) h := by
  intro z hz
  obtain ⟨hzS, hz0⟩ := Finset.mem_filter.mp hz
  obtain ⟨h1, h2⟩ := hH z hzS
  exact ⟨Finset.mem_filter.mpr ⟨h1, neg_ne_zero.mpr hz0⟩, h2⟩

/-- For a Hermitian hopping, `H g = c₀ g + H′ g` with `H′` the off-diagonal part. -/
theorem e1_hopApply_split {d : ℕ} {S : Finset (Fin d → ℤ)} {h : (Fin d → ℤ) → ℂ} (hH : IsHermitianHopping d S h)
    (g : (Fin d → ℤ) → ℂ) (x : Fin d → ℤ) :
    hopApply d S h g x = (hopOnsite d S h : ℂ) * g x + hopApply d (S.filter (· ≠ 0)) h g x := by
  rw [hopApply, hopApply, ← Finset.sum_filter_add_sum_filter_not S (fun z => z ≠ 0), add_comm]
  congr 1
  have hf : S.filter (fun z => ¬ z ≠ 0) = S.filter (fun z => z = 0) := by
    refine Finset.filter_congr fun z _ => ?_
    exact not_not
  rw [hf, Finset.filter_eq', hopOnsite]
  split_ifs with h0
  · rw [Finset.sum_singleton, sub_zero]
    congr 1
    have := (hH 0 h0).2
    rw [neg_zero] at this
    exact (Complex.conj_eq_iff_re.mp this.symm).symm
  · rw [Finset.sum_empty, Complex.ofReal_zero, zero_mul]

/-- `H′ (φ g) = φ H′ g` for a constant `φ`. -/
theorem e1_hopApply_const_mul {d : ℕ} (S : Finset (Fin d → ℤ)) (h : (Fin d → ℤ) → ℂ) (φ : ℂ)
    (g : (Fin d → ℤ) → ℂ) (x : Fin d → ℤ) :
    hopApply d S h (fun y => φ * g y) x = φ * hopApply d S h g x := by
  rw [hopApply, hopApply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun z _ => by ring

/-- The gauge: `v(t) = e^{−itc₀} u(t)` solves the equation of the off-diagonal part with the same datum. -/
theorem e1_gauge {d : ℕ} {S : Finset (Fin d → ℤ)} {h : (Fin d → ℤ) → ℂ} (hH : IsHermitianHopping d S h)
    (f : LatticeL2 d) (u : ℝ → LatticeL2 d) (hu : IsFiniteRangeSolution d S h f u) :
    IsFiniteRangeSolution d (S.filter (· ≠ 0)) h f
      (fun s => Complex.exp (-(Complex.I * (hopOnsite d S h : ℂ) * (s : ℂ))) • u s) := by
  obtain ⟨hu0, hud⟩ := hu
  refine ⟨by simp [hu0], fun s => ?_⟩
  obtain ⟨w, hw, hwx⟩ := hud s
  have h1 : HasDerivAt (fun r : ℝ => -(Complex.I * (hopOnsite d S h : ℂ) * (r : ℂ)))
      (-(Complex.I * (hopOnsite d S h : ℂ))) s := by
    have h0 := (((hasDerivAt_id s).ofReal_comp).const_mul (Complex.I * (hopOnsite d S h : ℂ))).neg
    convert h0 using 1
    · rfl
    · simp
  refine ⟨Complex.exp (-(Complex.I * (hopOnsite d S h : ℂ) * (s : ℂ))) • w +
    (Complex.exp (-(Complex.I * (hopOnsite d S h : ℂ) * (s : ℂ))) * -(Complex.I * (hopOnsite d S h : ℂ))) • u s,
    h1.cexp.smul hw, fun x => ?_⟩
  simp only [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [hwx, e1_hopApply_split hH, e1_hopApply_const_mul]
  ring

/-- **E1** Given C1, N1, N2 and N3, CHEB-E: the gauge-restored Chebyshev sum is within `e_{N,M}(tR) ‖f‖` of `u(t)`. -/
theorem chebPropFacts : OscInt.Blueprint.ChebPropagation.ChebPropFacts := by
  intro hC1 hN1 hN2 hN3 d S h hH f u hu t N M
  obtain ⟨B, hB, hBn, hBs⟩ := hN1 d S h hH
  obtain ⟨A, hA, hAn⟩ := OscInt.FiniteRangeAux.opFacts d (S.filter (· ≠ 0)) h
  have hH' := e1_hermitian_filter hH
  have hRnn : 0 ≤ chebScale d S h :=
    Finset.sum_nonneg fun z _ => add_nonneg (abs_nonneg _) (abs_nonneg _)
  -- `A′ = R • 𝒮`
  have hAB : A = ((chebScale d S h : ℝ) : ℂ) • B := by
    refine ContinuousLinearMap.ext fun g => lp.ext (funext fun x => ?_)
    rw [smul_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, hA g x, hB g x, chebStep]
    by_cases hR : chebScale d S h = 0
    · have hz : ∀ z ∈ S.filter (· ≠ 0), h z = 0 := by
        intro z hz
        have h0 := (Finset.sum_eq_zero_iff_of_nonneg
          (fun z _ => add_nonneg (abs_nonneg (h z).re) (abs_nonneg (h z).im))).mp hR z hz
        obtain ⟨hre, him⟩ := (add_eq_zero_iff_of_nonneg (abs_nonneg _) (abs_nonneg _)).mp h0
        exact Complex.ext (abs_eq_zero.mp hre) (abs_eq_zero.mp him)
      have : hopApply d (S.filter (· ≠ 0)) h (fun y => g y) x = 0 :=
        Finset.sum_eq_zero fun z hz' => by rw [hz z hz', zero_mul]
      rw [this, zero_div, mul_zero]
    · rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hR)]
  -- `hopMass d S′ h ≤ R`
  have hmass : hopMass d (S.filter (· ≠ 0)) h ≤ chebScale d S h :=
    Finset.sum_le_sum fun z _ => Complex.norm_le_abs_re_add_abs_im (h z)
  -- the gauge-removed solution and its Taylor bound (F-taylor)
  have hv := e1_gauge hH f u hu
  have hT := OscInt.FiniteRangeAux.taylorFacts d (S.filter (· ≠ 0)) h A hA hAn
    (OscInt.API.finiteRangeNorm d (S.filter (· ≠ 0)) h hH') f _ hv t M
  -- the Taylor sum is the Chebyshev sum up to `M` (C1 at `a = tR`)
  set cn : ℕ → ℂ := fun n => chebCoeff (t * chebScale d S h) M n with hcn
  set Q : ℕ → LatticeL2 d := fun n => (Polynomial.aeval B (Polynomial.Chebyshev.T ℂ n)) f with hQ
  have hser : ∑ k ∈ Finset.range (M + 1), ((Complex.I * t) ^ k / (k.factorial : ℂ)) • (A ^ k) f =
      ∑ n ∈ Finset.range (M + 1), cn n • Q n := by
    have hp := congrArg (fun p => (Polynomial.aeval B p) f) (hC1 (t * chebScale d S h) M)
    simp only [map_sum, map_mul, Polynomial.aeval_C, Polynomial.aeval_X_pow, Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc, one_mul, sum_apply, smul_apply] at hp
    rw [hcn, hQ]
    refine Eq.trans ?_ (hp.trans ?_)
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [hAB, smul_pow, smul_apply, smul_smul]
      congr 1
      push_cast
      ring
    · rfl
  -- the candidate `w`
  set w0 : LatticeL2 d := ∑ n ∈ Finset.range (N + 1), cn n • Q n with hw0
  refine ⟨Complex.exp (Complex.I * ((t * hopOnsite d S h : ℝ) : ℂ)) • w0, fun x => ?_, ?_⟩
  · rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, hw0, lp.coeFn_sum, Finset.sum_apply, chebPoly]
    congr 1
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, hQ]
    exact congrArg _ (hN2 d S h B hB n f x)
  · have hunit : ‖Complex.exp (Complex.I * ((t * hopOnsite d S h : ℝ) : ℂ))‖ = 1 := by
      rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I _
    have hut : u t - Complex.exp (Complex.I * ((t * hopOnsite d S h : ℝ) : ℂ)) • w0 =
        Complex.exp (Complex.I * ((t * hopOnsite d S h : ℝ) : ℂ)) •
          (Complex.exp (-(Complex.I * (hopOnsite d S h : ℂ) * (t : ℂ))) • u t - w0) := by
      rw [smul_sub, smul_smul, ← Complex.exp_add,
        show Complex.I * ((t * hopOnsite d S h : ℝ) : ℂ) + -(Complex.I * (hopOnsite d S h : ℂ) * (t : ℂ)) = 0 by
          push_cast; ring,
        Complex.exp_zero, one_smul]
    have hsplit := e1_sum_split (fun n => cn n • Q n) N M
      (fun n hn => by simp only [hcn, e1_chebCoeff_eq_zero _ hn, zero_smul])
    rw [hser] at hT
    calc ‖u t - Complex.exp (Complex.I * ((t * hopOnsite d S h : ℝ) : ℂ)) • w0‖
        = ‖(Complex.exp (-(Complex.I * (hopOnsite d S h : ℂ) * (t : ℂ))) • u t -
            ∑ n ∈ Finset.range (M + 1), cn n • Q n) + ∑ n ∈ Finset.Ioc N M, cn n • Q n‖ := by
          rw [hut, norm_smul, hunit, one_mul, hsplit, hw0]
          congr 1
          abel
      _ ≤ (|t| * hopMass d (S.filter (· ≠ 0)) h) ^ (M + 1) / ((M + 1).factorial : ℝ) * ‖f‖ +
            ∑ n ∈ Finset.Ioc N M, (|(cn n).re| + |(cn n).im|) * ‖f‖ := by
          refine (norm_add_le _ _).trans (add_le_add hT ?_)
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)
          rw [norm_smul]
          exact mul_le_mul (Complex.norm_le_abs_re_add_abs_im _) (hN3 d B hBn hBs n f) (norm_nonneg _)
            (add_nonneg (abs_nonneg _) (abs_nonneg _))
      _ ≤ chebRadius (t * chebScale d S h) N M * ‖f‖ := by
          rw [chebRadius, add_mul, Finset.sum_mul]
          refine add_le_add (mul_le_mul_of_nonneg_right ?_ (norm_nonneg f)) le_rfl
          refine div_le_div_of_nonneg_right (pow_le_pow_left₀
            (mul_nonneg (abs_nonneg t) (Finset.sum_nonneg fun z _ => norm_nonneg _)) ?_ _) (Nat.cast_nonneg _)
          rw [abs_mul, abs_of_nonneg hRnn]
          exact mul_le_mul_of_nonneg_left hmass (abs_nonneg t)


end OscInt.ChebPropagationAux
