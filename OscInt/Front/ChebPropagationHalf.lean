/-
Copyright (c) 2026 Thomas Falk III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Falk III
SPDX-License-Identifier: Apache-2.0
-/
import Blueprint.ChebPropagation
import OscInt.Front.FiniteRangePropagationDelta

/-! # Batch CHEB, part R1: N1 and N2 imply CHEB-R (route `docs/proof-CHEB.md`)

`T_{2m} = 2 T_m² − 1` and `T_{2m+1} = 2 T_m T_{m+1} − X` (`T_mul_T`). For the operator `𝒮` of N1 the polynomials
`T_m(𝒮)` are symmetric (two-step induction on `m`, since they commute with `𝒮`), so the coordinate `x` of
`T_m(𝒮) v` is `⟪T_m(𝒮) δ_x, v⟫`, a sum over `ℤ^d` that is finite because `T_m(𝒮) δ_x` vanishes outside the sites
reachable from `x` in at most `m` off-diagonal hops (a support lemma by induction on `m`). Coordinates by N2.
-/

namespace OscInt.ChebPropagationAux

open OscInt.Statements OscInt.Blueprint.ChebPropagation Polynomial

/-- A polynomial in `B` commutes with `B`. -/
theorem r1_aeval_mul_comm {d : ℕ} (B : LatticeL2 d →L[ℂ] LatticeL2 d) (p : ℂ[X]) :
    aeval B p * B = B * aeval B p := by
  calc aeval B p * B = aeval B (p * X) := by rw [map_mul, aeval_X]
    _ = aeval B (X * p) := by rw [mul_comm]
    _ = B * aeval B p := by rw [map_mul, aeval_X]

/-- For a symmetric `B`, every `T_n(B)` is symmetric. -/
theorem r1_aeval_T_symm {d : ℕ} (B : LatticeL2 d →L[ℂ] LatticeL2 d)
    (hB : ∀ g g' : LatticeL2 d, inner ℂ (B g) g' = inner ℂ g (B g')) :
    ∀ (n : ℕ) (g g' : LatticeL2 d), inner ℂ (aeval B (Chebyshev.T ℂ n) g) g' =
      inner ℂ g (aeval B (Chebyshev.T ℂ n) g') := by
  have key : ∀ n : ℕ, (∀ g g' : LatticeL2 d, inner ℂ (aeval B (Chebyshev.T ℂ n) g) g' =
      inner ℂ g (aeval B (Chebyshev.T ℂ n) g')) ∧
      (∀ g g' : LatticeL2 d, inner ℂ (aeval B (Chebyshev.T ℂ (n + 1 : ℕ)) g) g' =
      inner ℂ g (aeval B (Chebyshev.T ℂ (n + 1 : ℕ)) g')) := by
    intro n
    induction n with
    | zero =>
      refine ⟨fun g g' => ?_, fun g g' => ?_⟩
      · simp [Chebyshev.T_zero]
      · simpa [Chebyshev.T_one] using hB g g'
    | succ n ih =>
      refine ⟨ih.2, fun g g' => ?_⟩
      have e : ((n + 1 + 1 : ℕ) : ℤ) = (n : ℤ) + 2 := by push_cast; ring
      have e1 : ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 := by push_cast; ring
      have hc : ∀ v : LatticeL2 d, aeval B (Chebyshev.T ℂ (n + 1 : ℕ)) (B v) =
          B (aeval B (Chebyshev.T ℂ (n + 1 : ℕ)) v) := fun v => by
        rw [← mul_apply_eq_comp, r1_aeval_mul_comm, mul_apply_eq_comp]
      rw [e, Chebyshev.T_add_two, ← e1]
      simp only [map_sub, map_mul, aeval_X, map_ofNat, sub_apply, mul_apply_eq_comp]
      rw [inner_sub_left, inner_sub_right, ih.1 g g']
      congr 1
      have h2 : ∀ v : LatticeL2 d, (2 : LatticeL2 d →L[ℂ] LatticeL2 d) v = (2 : ℂ) • v := fun v => by
        rw [ContinuousLinearMap.ofNat_apply, two_smul, two_smul]
      rw [h2, h2, inner_smul_left, inner_smul_right, hB, ih.2, hc, map_ofNat]
  exact fun n => (key n).1

/-- One application of `chebStep` enlarges the support by one off-diagonal hop. -/
theorem r1_chebStep_supp (d : ℕ) (S : Finset (Fin d → ℤ)) (h : (Fin d → ℤ) → ℂ) (g : (Fin d → ℤ) → ℂ)
    (x : Fin d → ℤ) (k : ℕ) (hg : ∀ s, s ∉ hopReach d (S.filter (· ≠ 0)) x k → g s = 0) :
    ∀ s, s ∉ hopReach d (S.filter (· ≠ 0)) x (k + 1) → chebStep d S h g s = 0 := by
  intro s hs
  rw [chebStep, hopApply, Finset.sum_eq_zero, zero_div]
  intro z hz
  rw [hg (s - z), mul_zero]
  intro hmem
  apply hs
  exact Finset.mem_union_right _ (Finset.mem_image₂.mpr ⟨s - z, hmem, z, hz, sub_add_cancel s z⟩)

/-- `T_n(𝒮) δ_x` vanishes outside the sites reachable from `x` in at most `n` off-diagonal hops. -/
theorem r1_chebApply_supp (d : ℕ) (S : Finset (Fin d → ℤ)) (h : (Fin d → ℤ) → ℂ) (x : Fin d → ℤ) :
    ∀ (n : ℕ) (s : Fin d → ℤ), s ∉ hopReach d (S.filter (· ≠ 0)) x n →
      chebApply d S h n (siteDelta d x) s = 0 := by
  have key : ∀ n : ℕ, (∀ s, s ∉ hopReach d (S.filter (· ≠ 0)) x n → chebApply d S h n (siteDelta d x) s = 0) ∧
      (∀ s, s ∉ hopReach d (S.filter (· ≠ 0)) x (n + 1) →
        chebApply d S h (n + 1) (siteDelta d x) s = 0) := by
    have h0 : ∀ s, s ∉ hopReach d (S.filter (· ≠ 0)) x 0 → chebApply d S h 0 (siteDelta d x) s = 0 := by
      intro s hs
      exact ite_eq_right (fun e => hs (by rw [e]; exact Finset.mem_singleton_self x))
    intro n
    induction n with
    | zero => exact ⟨h0, r1_chebStep_supp d S h _ x 0 h0⟩
    | succ n ih =>
      refine ⟨ih.2, fun s hs => ?_⟩
      show 2 * chebStep d S h (chebApply d S h (n + 1) (siteDelta d x)) s - chebApply d S h n (siteDelta d x) s = 0
      have hsub : hopReach d (S.filter (· ≠ 0)) x n ⊆ hopReach d (S.filter (· ≠ 0)) x (n + 1 + 1) :=
        Finset.subset_union_left.trans Finset.subset_union_left
      rw [r1_chebStep_supp d S h _ x (n + 1) ih.2 s hs, ih.1 s (fun hm => hs (hsub hm)), mul_zero, sub_zero]
  exact fun n => (key n).1

/-- The coordinate `x` of `T_m(𝒮) v` is the finite sum `Σ_s conj((T_m(𝒮) δ_x)(s)) v(s)` over the reachable set. -/
theorem r1_coord_eq_sum (d : ℕ) (S : Finset (Fin d → ℤ)) (h : (Fin d → ℤ) → ℂ)
    (B : LatticeL2 d →L[ℂ] LatticeL2 d)
    (hB : ∀ (g : LatticeL2 d) (x : Fin d → ℤ), B g x = chebStep d S h (fun y => g y) x)
    (hsym : ∀ g g' : LatticeL2 d, inner ℂ (B g) g' = inner ℂ g (B g')) (hN2 : ChebPolyOpFacts)
    (m : ℕ) (x : Fin d → ℤ) (v : LatticeL2 d) :
    (aeval B (Chebyshev.T ℂ m) v) x =
      ∑ s ∈ hopReach d (S.filter (· ≠ 0)) x m,
        (starRingEnd ℂ) (chebApply d S h m (siteDelta d x) s) * v s := by
  obtain ⟨hcx, -⟩ := OscInt.FiniteRangePropagationAux.P1.deltaFacts d x
  have hPx : ∀ s, (aeval B (Chebyshev.T ℂ m) (lp.single 2 x 1)) s = chebApply d S h m (siteDelta d x) s := by
    intro s
    rw [hN2 d S h B hB m _ s, hcx]
  have e1 : (aeval B (Chebyshev.T ℂ m) v) x = inner ℂ (lp.single 2 x (1 : ℂ)) (aeval B (Chebyshev.T ℂ m) v) := by
    rw [lp.inner_single_left, RCLike.inner_apply, map_one, mul_one]
  rw [e1, ← r1_aeval_T_symm B hsym m, lp.inner_eq_tsum]
  rw [tsum_eq_sum (s := hopReach d (S.filter (· ≠ 0)) x m)]
  · refine Finset.sum_congr rfl fun s _ => ?_
    rw [RCLike.inner_apply, hPx, mul_comm]
  · intro s hs
    rw [RCLike.inner_apply, hPx, r1_chebApply_supp d S h x m s hs, map_zero, mul_zero]

/-- **R1** Given N1 and N2, CHEB-R: the half-depth identities for unit data. -/
theorem chebHalfFacts : OscInt.Blueprint.ChebPropagation.ChebHalfFacts := by
  intro hN1 hN2 d S h hH x y m
  obtain ⟨B, hB, -, hsym⟩ := hN1 d S h hH
  obtain ⟨hcy, -⟩ := OscInt.FiniteRangePropagationAux.P1.deltaFacts d y
  have hPy : ∀ (n : ℕ) (s : Fin d → ℤ),
      (aeval B (Chebyshev.T ℂ n) (lp.single 2 y 1)) s = chebApply d S h n (siteDelta d y) s := by
    intro n s
    rw [hN2 d S h B hB n _ s, hcy]
  have h2 : ∀ v : LatticeL2 d, (2 : LatticeL2 d →L[ℂ] LatticeL2 d) v = (2 : ℂ) • v := fun v => by
    rw [ContinuousLinearMap.ofNat_apply, two_smul, two_smul]
  refine ⟨?_, ?_⟩
  · have hT : Chebyshev.T ℂ ((2 * m : ℕ) : ℤ) = 2 * Chebyshev.T ℂ m * Chebyshev.T ℂ m - 1 := by
      have := Chebyshev.T_mul_T ℂ m m
      rw [sub_self, Chebyshev.T_zero] at this
      rw [show ((2 * m : ℕ) : ℤ) = (m : ℤ) + m by push_cast; ring]
      linear_combination -this
    rw [← hPy, hT]
    simp only [map_sub, map_mul, map_ofNat, map_one, sub_apply, mul_apply_eq_comp,
      one_apply_eq_self, h2, lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [r1_coord_eq_sum d S h B hB hsym hN2 m x, congrFun hcy x]
    congr 2
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [hPy]
  · have hT : Chebyshev.T ℂ ((2 * m + 1 : ℕ) : ℤ) =
        2 * Chebyshev.T ℂ m * Chebyshev.T ℂ ((m + 1 : ℕ) : ℤ) - X := by
      have := Chebyshev.T_mul_T ℂ m ((m + 1 : ℕ) : ℤ)
      rw [show (m : ℤ) - ((m + 1 : ℕ) : ℤ) = -1 by push_cast; ring, Chebyshev.T_neg, Chebyshev.T_one] at this
      rw [show ((2 * m + 1 : ℕ) : ℤ) = (m : ℤ) + ((m + 1 : ℕ) : ℤ) by push_cast; ring]
      linear_combination -this
    rw [← hPy, hT]
    simp only [map_sub, map_mul, map_ofNat, aeval_X, sub_apply, mul_apply_eq_comp,
      h2, lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [r1_coord_eq_sum d S h B hB hsym hN2 m x, hB, hcy]
    congr 2
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [hPy]


end OscInt.ChebPropagationAux
