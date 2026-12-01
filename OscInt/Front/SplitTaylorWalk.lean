/-
Copyright (c) 2026 Thomas Falk III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Falk III
SPDX-License-Identifier: Apache-2.0
-/
import Blueprint.SplitTaylor
import OscInt.Front.FiniteRangeOp
import OscInt.Front.FiniteRangeSymm
import OscInt.Front.FiniteRangePow
import OscInt.Front.FiniteRangePropagationDelta
import OscInt.Front.FiniteRangePropagationSupp

/-!
# Batch SPLIT, parts S1 and S4: half-depth walks and the norm of `Aᵏ δ_y` as a finite sum

Route `docs/proof-SPLIT.md`, parts S1 and S4; interfaces `Blueprint/SplitTaylor.lean`. S1 (`walkPairFacts`): with `A`
from F-op, `(H^{p+q} δ_y)(x) = ⟪δ_x, A^{p+q} δ_y⟫ = ⟪A^p δ_x, A^q δ_y⟫` (`lp.inner_single_left`, F-sym by induction
on `p`), then `lp.inner_eq_tsum` and P-supp with `tsum_eq_sum`; coordinates by F-pow and P-delta. S4
(`normSumFacts`): `‖g‖^2 = Σ'_s ‖g(s)‖^2` (`lp.norm_rpow_eq_tsum`, `p = 2`), finite by P-supp, and `Real.sqrt_sq`.
-/

namespace OscInt.SplitTaylorAux

open OscInt.Statements OscInt.Blueprint.FiniteRange OscInt.Blueprint.SplitTaylor

/-- The coordinates of `Aᵏ δ_w` are the iterates `(Hᵏ δ_w)(s)` (F-pow and P-delta). -/
theorem s1_coord (d : ℕ) (S : Finset (Fin d → ℤ)) (h : (Fin d → ℤ) → ℂ) (A : LatticeL2 d →L[ℂ] LatticeL2 d)
    (hA : IsHopOp d S h A) (k : ℕ) (w s : Fin d → ℤ) :
    (A ^ k) (lp.single 2 w (1 : ℂ) : LatticeL2 d) s = (hopApply d S h)^[k] (siteDelta d w) s := by
  rw [OscInt.FiniteRangeAux.powFacts d S h A hA k _ s, (OscInt.FiniteRangePropagationAux.P1.deltaFacts d w).1]

/-- For a Hermitian hopping, `⟪g, A^{p+q} g'⟫ = ⟪A^p g, A^q g'⟫` (F-sym, by induction on `p`). -/
theorem s1_inner_pow (d : ℕ) (S : Finset (Fin d → ℤ)) (h : (Fin d → ℤ) → ℂ) (hH : IsHermitianHopping d S h)
    (A : LatticeL2 d →L[ℂ] LatticeL2 d) (hA : IsHopOp d S h A) (g g' : LatticeL2 d) :
    ∀ p q : ℕ, inner ℂ g ((A ^ (p + q)) g') = inner ℂ ((A ^ p) g) ((A ^ q) g') := by
  intro p
  induction p with
  | zero => intro q; simp
  | succ p ih =>
    intro q
    rw [show p + 1 + q = p + (q + 1) by omega, ih (q + 1), pow_succ' A q, pow_succ' A p,
      mul_apply_eq_comp, mul_apply_eq_comp,
      OscInt.FiniteRangeAux.symmFacts d S h hH A hA]

/-- **S1** SPLIT-T: `(H^{p+q} δ_y)(x) = Σ_{s ∈ R_p(x)} conj((H^p δ_x)(s)) (H^q δ_y)(s)` for Hermitian `h`. -/
theorem walkPairFacts : OscInt.Blueprint.SplitTaylor.WalkPairFacts := by
  intro d S h hH x y p q
  obtain ⟨A, hA, -⟩ := OscInt.FiniteRangeAux.opFacts d S h
  have key := s1_inner_pow d S h hH A hA (lp.single 2 x (1 : ℂ) : LatticeL2 d)
    (lp.single 2 y (1 : ℂ) : LatticeL2 d) p q
  rw [lp.inner_single_left, lp.inner_eq_tsum, RCLike.inner_apply, map_one, mul_one] at key
  rw [← s1_coord d S h A hA (p + q) y x, key, tsum_eq_sum (s := hopReach d S x p)]
  · refine Finset.sum_congr rfl fun s _ => ?_
    rw [RCLike.inner_apply, s1_coord d S h A hA p x s, s1_coord d S h A hA q y s, mul_comm]
  · intro s hs
    rw [s1_coord d S h A hA p x s, (OscInt.FiniteRangePropagationAux.P1.suppFacts d S h x).1 p s hs,
      inner_zero_left]

/-- **S4** `‖Aᵏ δ_y‖ = √(Σ_{s ∈ R_k(y)} ‖(Hᵏ δ_y)(s)‖²)`. -/
theorem normSumFacts : OscInt.Blueprint.SplitTaylor.NormSumFacts := by
  intro d S h A hA y k
  have h2 : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
  have hn := lp.norm_rpow_eq_tsum h2 ((A ^ k) (lp.single 2 y (1 : ℂ) : LatticeL2 d))
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hn
  rw [tsum_eq_sum (s := hopReach d S y k)] at hn
  · simp only [s1_coord d S h A hA k y] at hn
    rw [← hn, Real.sqrt_sq (norm_nonneg _)]
  · intro s hs
    rw [s1_coord d S h A hA k y s, (OscInt.FiniteRangePropagationAux.P1.suppFacts d S h y).1 k s hs, norm_zero,
      zero_pow two_ne_zero]

end OscInt.SplitTaylorAux
