/-
Copyright (c) 2026 Thomas Falk III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Falk III
SPDX-License-Identifier: Apache-2.0
-/
import Blueprint.ChebPropagation
import OscInt.Front.FiniteRangeOp
import OscInt.Front.FiniteRangeSymm

/-! # Batch CHEB, part N1, N2, N3: the normalised step operator and its Chebyshev polynomials

Route `docs/proof-CHEB.md`, parts N1, N2, N3. N1: `𝒮 = R⁻¹ • A'` with `A'` the operator of F-op on `S' = S \ {0}`
(`opFacts`), norm at most `R⁻¹ · hopMass ≤ 1`, symmetric by F-sym (`symmFacts`) since `R⁻¹` is real. N2: induction on
`n` with `T_{n+2} = 2X T_{n+1} − T_n` through `Polynomial.aeval`. N3: by the Pell identity
`T_n² + (1 − X²) U_{n−1}² = 1` (proved in any commutative ring by induction), which gives
`‖g‖² = ‖T_n(B) g‖² + ‖U_{n−1}(B) g‖² − ‖B U_{n−1}(B) g‖²` for symmetric `B`; no functional calculus is used.
-/

namespace OscInt.ChebPropagationAux

open OscInt.Statements OscInt.Blueprint.ChebPropagation Polynomial

/-! ### N1 -/

/-- The hopping mass on the off-diagonal offsets is at most the scale `R`. -/
theorem n1_hopMass_le_chebScale (d : ℕ) (S : Finset (Fin d → ℤ)) (h : (Fin d → ℤ) → ℂ) :
    hopMass d (S.filter (· ≠ 0)) h ≤ chebScale d S h :=
  Finset.sum_le_sum fun z _ => Complex.norm_le_abs_re_add_abs_im (h z)

/-- The scale `R` is nonnegative. -/
theorem n1_chebScale_nonneg (d : ℕ) (S : Finset (Fin d → ℤ)) (h : (Fin d → ℤ) → ℂ) : 0 ≤ chebScale d S h :=
  Finset.sum_nonneg fun _ _ => add_nonneg (abs_nonneg _) (abs_nonneg _)

/-- A Hermitian hopping stays Hermitian on the off-diagonal offsets `S \ {0}`. -/
theorem n1_isHermitian_filter (d : ℕ) (S : Finset (Fin d → ℤ)) (h : (Fin d → ℤ) → ℂ)
    (hH : IsHermitianHopping d S h) : IsHermitianHopping d (S.filter (· ≠ 0)) h := by
  intro z hz
  rw [Finset.mem_filter] at hz
  refine ⟨Finset.mem_filter.mpr ⟨(hH z hz.1).1, neg_ne_zero.mpr hz.2⟩, (hH z hz.1).2⟩

/-- **N1**, the exact blueprint type. -/
theorem chebStepOpFacts : ChebStepOpFacts := by
  intro d S h hH
  obtain ⟨A, hA, hAn⟩ := OscInt.FiniteRangeAux.opFacts d (S.filter (· ≠ 0)) h
  set R : ℝ := chebScale d S h with hRdef
  have hR0 : 0 ≤ R := n1_chebScale_nonneg d S h
  refine ⟨((R⁻¹ : ℝ) : ℂ) • A, ?_, ?_, ?_⟩
  · intro g x
    rw [smul_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, hA g x, chebStep,
      Complex.ofReal_inv, div_eq_inv_mul]
  · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hR0)]
    have hAR : ‖A‖ ≤ R := hAn.trans (n1_hopMass_le_chebScale d S h)
    rcases hR0.eq_or_lt with hR | hR
    · rw [← hR, inv_zero, zero_mul]
      exact zero_le_one
    · exact (inv_mul_le_one₀ hR).mpr hAR
  · intro g g'
    have hs := OscInt.FiniteRangeAux.symmFacts d (S.filter (· ≠ 0)) h (n1_isHermitian_filter d S h hH) A hA g g'
    rw [smul_apply, smul_apply, inner_smul_left, inner_smul_right,
      Complex.conj_ofReal, hs]

/-! ### N2 -/

/-- **N2**, the exact blueprint type. -/
theorem chebPolyOpFacts : ChebPolyOpFacts := by
  intro d S h B hB
  have key : ∀ n : ℕ,
      (∀ (g : LatticeL2 d) (x : Fin d → ℤ),
        (aeval B (Chebyshev.T ℂ n)) g x = chebApply d S h n (fun y => g y) x) ∧
      (∀ (g : LatticeL2 d) (x : Fin d → ℤ),
        (aeval B (Chebyshev.T ℂ (n + 1 : ℕ))) g x = chebApply d S h (n + 1) (fun y => g y) x) := by
    intro n
    induction n with
    | zero =>
      refine ⟨fun g x => ?_, fun g x => ?_⟩
      · simp only [Nat.cast_zero, Chebyshev.T_zero, map_one, one_apply_eq_self]
        rfl
      · simp only [zero_add, Nat.cast_one, Chebyshev.T_one, aeval_X]
        exact hB g x
    | succ k ih =>
      refine ⟨ih.2, fun g x => ?_⟩
      have hidx : ((k + 1 + 1 : ℕ) : ℤ) = (k : ℤ) + 2 := by push_cast; ring
      have hidx1 : (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) := by push_cast; ring
      have hpoly : (2 : ℂ[X]) * X * Chebyshev.T ℂ ((k + 1 : ℕ) : ℤ) =
          X * Chebyshev.T ℂ ((k + 1 : ℕ) : ℤ) + X * Chebyshev.T ℂ ((k + 1 : ℕ) : ℤ) := by ring
      rw [hidx, Chebyshev.T_add_two, hidx1, hpoly, map_sub, map_add, map_mul, aeval_X, sub_apply, add_apply,
        mul_apply_eq_comp, lp.coeFn_sub, lp.coeFn_add, Pi.sub_apply, Pi.add_apply, hB, ih.1 g x]
      have hfun : (fun y => (aeval B (Chebyshev.T ℂ ((k + 1 : ℕ) : ℤ))) g y) =
          chebApply d S h (k + 1) (fun y => g y) := funext fun y => ih.2 g y
      rw [hfun]
      show _ = 2 * chebStep d S h (chebApply d S h (k + 1) (fun y => g y)) x - chebApply d S h k (fun y => g y) x
      ring
  exact fun n g x => (key n).1 g x

/-! ### N3 -/

/-- The Pell identity of the Chebyshev polynomials: `T_n² + (1 − X²) U_{n−1}² = 1`. -/
theorem n3_pell (R : Type*) [CommRing R] (n : ℕ) :
    Chebyshev.T R n ^ 2 + (1 - X ^ 2) * Chebyshev.U R ((n : ℤ) - 1) ^ 2 = 1 := by
  induction n with
  | zero => simp [Chebyshev.T_zero, Chebyshev.U_neg_one]
  | succ k ih =>
    have h1 : Chebyshev.T R ((k : ℤ) + 1) =
        X * Chebyshev.T R k - (1 - X ^ 2) * Chebyshev.U R ((k : ℤ) - 1) := by
      have e := Chebyshev.T_eq_X_mul_T_sub_pol_U R ((k : ℤ) - 1)
      rwa [show (k : ℤ) - 1 + 2 = (k : ℤ) + 1 by ring, show (k : ℤ) - 1 + 1 = (k : ℤ) by ring] at e
    have h2 : Chebyshev.U R (k : ℤ) = X * Chebyshev.U R ((k : ℤ) - 1) + Chebyshev.T R k := by
      have e := Chebyshev.U_eq_X_mul_U_add_T R ((k : ℤ) - 1)
      rwa [show (k : ℤ) - 1 + 1 = (k : ℤ) by ring] at e
    rw [show ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 by push_cast; ring, show (k : ℤ) + 1 - 1 = (k : ℤ) by ring, h1, h2]
    linear_combination ih

/-- The symmetry predicate `⟨A g, g'⟩ = ⟨g, A g'⟩` for an operator on `ℓ²(ℤ^d)`. -/
def n3_Symm {d : ℕ} (A : LatticeL2 d →L[ℂ] LatticeL2 d) : Prop :=
  ∀ g g' : LatticeL2 d, inner ℂ (A g) g' = inner ℂ g (A g')

/-- A polynomial with integer coefficients in a symmetric operator is symmetric. -/
theorem n3_symm_aeval_int {d : ℕ} (B : LatticeL2 d →L[ℂ] LatticeL2 d) (hB : n3_Symm B) (q : ℤ[X]) :
    n3_Symm (aeval B (q.map (Int.castRingHom ℂ))) := by
  -- Powers of `B` are symmetric.
  have hpow : ∀ k : ℕ, n3_Symm (B ^ k) := by
    intro k
    induction k with
    | zero => intro g g'; simp only [pow_zero, one_apply_eq_self]
    | succ k ihk =>
      intro g g'
      -- `⟨Bᵏ B g, g'⟩ = ⟨g, B Bᵏ g'⟩`, and `B Bᵏ = Bᵏ⁺¹ = Bᵏ B` (`pow_succ'`, `pow_succ`).
      rw [pow_succ, mul_apply_eq_comp, ihk, hB, ← mul_apply_eq_comp B (B ^ k), ← pow_succ', pow_succ]
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
    intro g g'
    rw [Polynomial.map_add, map_add, add_apply, add_apply, inner_add_left, inner_add_right, hp, hq]
  | monomial k a =>
    intro g g'
    rw [Polynomial.map_monomial, aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      smul_apply, smul_apply, inner_smul_left, inner_smul_right,
      eq_intCast, map_intCast, hpow k g g']

/-- **N3**, the exact blueprint type (by the Pell identity; no continuous functional calculus). -/
theorem chebContractFacts : ChebContractFacts := by
  intro d B hBn hBs n g
  set P := aeval B (Chebyshev.T ℂ n) with hPdef
  set Q := aeval B (Chebyshev.U ℂ ((n : ℤ) - 1)) with hQdef
  have hP : n3_Symm P := by
    rw [hPdef, ← Chebyshev.map_T (Int.castRingHom ℂ)]
    exact n3_symm_aeval_int B hBs _
  have hQ : n3_Symm Q := by
    rw [hQdef, ← Chebyshev.map_U (Int.castRingHom ℂ)]
    exact n3_symm_aeval_int B hBs _
  -- The Pell identity in the operator algebra: `P² + Q² − Q B² Q = 1`.
  have hpell : P * P + Q * Q - Q * (B * B) * Q = 1 := by
    have e' : Chebyshev.T ℂ n * Chebyshev.T ℂ n + Chebyshev.U ℂ ((n : ℤ) - 1) * Chebyshev.U ℂ ((n : ℤ) - 1) -
        Chebyshev.U ℂ ((n : ℤ) - 1) * (X * X) * Chebyshev.U ℂ ((n : ℤ) - 1) = 1 := by
      rw [← n3_pell ℂ n]; ring
    have e2 := congrArg (aeval B) e'
    simpa only [map_sub, map_add, map_mul, aeval_X, map_one] using e2
  -- Apply to `g` and pair with `g`.
  have hinner : inner ℂ g g = inner ℂ (P g) (P g) + inner ℂ (Q g) (Q g) - inner ℂ (B (Q g)) (B (Q g)) := by
    have e := congrArg (fun A : LatticeL2 d →L[ℂ] LatticeL2 d => inner ℂ g (A g)) hpell
    simp only [sub_apply, add_apply, mul_apply_eq_comp, one_apply_eq_self, inner_sub_right,
      inner_add_right] at e
    rw [← e, hP, hQ, hBs, hQ]
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K,
    inner_self_eq_norm_sq_to_K] at hinner
  have hreal : ‖g‖ ^ 2 = ‖P g‖ ^ 2 + ‖Q g‖ ^ 2 - ‖B (Q g)‖ ^ 2 := by exact_mod_cast hinner
  have hBQ : ‖B (Q g)‖ ≤ ‖Q g‖ :=
    (B.le_opNorm (Q g)).trans (mul_le_of_le_one_left (norm_nonneg _) hBn)
  have hsq : ‖P g‖ ^ 2 ≤ ‖g‖ ^ 2 := by
    nlinarith [pow_le_pow_left₀ (norm_nonneg (B (Q g))) hBQ 2]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp hsq

end OscInt.ChebPropagationAux

