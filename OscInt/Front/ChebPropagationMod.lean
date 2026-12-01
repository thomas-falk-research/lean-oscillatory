/-
Copyright (c) 2026 Thomas Falk III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Falk III
SPDX-License-Identifier: Apache-2.0
-/
import Blueprint.ChebPropagation
import OscInt.Front.FiniteRangeFinal
import OscInt.Front.FiniteRangePropagationDelta

/-! # Batch CHEB, part M1: CHEB-E and CHEB-X imply CHEB-M (route `docs/proof-CHEB.md`)

Existence and uniqueness are FRG-E. For a solution with datum `δ_y`, CHEB-E at `t = a/b` gives `w` within
`e_{N,M}(tR)` of `u(t)` in `ℓ²`; with `R = R'/D` one has `tR = α`, and the site value `w(x)` is the gauge factor
times the centre `P` (term by term: `n = 0` by definition, `n ≥ 1` by CHEB-X when `R' > 0`, and by `c_n(0, M) = 0`
when `R' = 0`). The modulus enclosures follow from the triangle inequality, `|u(t, x)| ≤ ‖u(t)‖ = 1` (FRG-N), and
the squared ones from the monotonicity of the square on `[0, ∞)`.
-/

namespace OscInt.ChebPropagationAux

open OscInt.Statements OscInt.Blueprint.ChebPropagation

/-- With `h = c/D` on `S`, the scale `R` is `R'/D`. -/
theorem m1_chebScale_eq (d : ℕ) (S : Finset (Fin d → ℤ)) (h : (Fin d → ℤ) → ℂ) (c : (Fin d → ℤ) → GaussianInt)
    (D : ℕ) (hD : 0 < D) (hc : ∀ z ∈ S, h z = GaussianInt.toComplex (c z) / (D : ℂ)) :
    chebScale d S h = (gaussChebScale d S c : ℝ) / (D : ℝ) := by
  have hD' : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  rw [chebScale, gaussChebScale, Int.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun z hz => ?_
  rw [hc z (Finset.mem_filter.mp hz).1, Complex.div_natCast_re, Complex.div_natCast_im, abs_div, abs_div,
    Nat.abs_cast, ← GaussianInt.intCast_re, ← GaussianInt.intCast_im, Int.cast_add, Int.cast_abs, Int.cast_abs,
    add_div]

/-- `c_n(0, M) = 0` for `n ≥ 1`. -/
theorem m1_chebCoeff_zero (M n : ℕ) (hn : 1 ≤ n) : chebCoeff 0 M n = 0 := by
  rw [chebCoeff]
  refine Finset.sum_eq_zero fun j hj => ?_
  have hj' : j ≠ 0 := by have := (Finset.mem_Icc.mp hj).1; omega
  split_ifs <;> simp [zero_pow hj']

/-- The centre term by term: `c_n(α, M) (T_n(𝒮) δ_y)(x) = c_n(α, M) B_n(x)/R'^n` (by CHEB-X when `R' > 0`). -/
theorem m1_term_eq (hX : ChebRecurrenceStatement) (d : ℕ) (S : Finset (Fin d → ℤ)) (h : (Fin d → ℤ) → ℂ)
    (c : (Fin d → ℤ) → GaussianInt) (D : ℕ) (hD : 0 < D)
    (hc : ∀ z ∈ S, h z = GaussianInt.toComplex (c z) / (D : ℂ)) (t : ℝ) (y : Fin d → ℤ) (M n : ℕ)
    (x : Fin d → ℤ) :
    chebCoeff (t * ((gaussChebScale d S c : ℝ) / (D : ℝ))) M n * chebApply d S h n (siteDelta d y) x =
      chebCoeff (t * ((gaussChebScale d S c : ℝ) / (D : ℝ))) M n *
        (GaussianInt.toComplex (gaussCheb d S c y n x) / ((gaussChebScale d S c : ℂ) ^ n)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · congr 1
    rw [pow_zero, div_one]
    show siteDelta d y x = GaussianInt.toComplex (if x = y then 1 else 0)
    rw [siteDelta]
    split_ifs
    · exact GaussianInt.toComplex_one.symm
    · exact GaussianInt.toComplex_zero.symm
  · have hnn : 0 ≤ gaussChebScale d S c :=
      Finset.sum_nonneg fun z _ => add_nonneg (abs_nonneg _) (abs_nonneg _)
    rcases hnn.lt_or_eq with hpos | hzero
    · rw [hX d S h c D hD hc hpos y n x]
    · rw [← hzero, Int.cast_zero, zero_div, mul_zero, m1_chebCoeff_zero M n hn, zero_mul, zero_mul]

/-- **M1** Given CHEB-E and CHEB-X, CHEB-M: the modulus and squared-modulus enclosures of the proposed kind
`hop-cheb-modulus` (no checker implements it). -/
theorem chebModFacts : OscInt.Blueprint.ChebPropagation.ChebModFacts := by
  intro hE hX d S h c D hD hc hH a b hb y N M x
  refine ⟨OscInt.API.finiteRangeExistsUnique d S h (lp.single 2 y 1), fun u hu => ?_⟩
  intro α P e w
  obtain ⟨hcoord, hnorm⟩ := OscInt.FiniteRangePropagationAux.P1.deltaFacts d y
  have hscale := m1_chebScale_eq d S h c D hD hc
  have htR : (a : ℝ) / (b : ℝ) * chebScale d S h = α := by rw [hscale]
  obtain ⟨v, hv, hdist⟩ := hE d S h hH (lp.single 2 y 1) u hu ((a : ℝ) / (b : ℝ)) N M
  rw [htR, hnorm, mul_one] at hdist
  -- the site value of `v` has the modulus of the centre
  have hvx : ‖v x‖ = ‖P‖ := by
    rw [hv x, norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul, chebPoly, htR, hcoord]
    refine congrArg norm (Finset.sum_congr rfl fun n _ => ?_)
    exact m1_term_eq hX d S h c D hD hc ((a : ℝ) / (b : ℝ)) y M n x
  -- the site value of `u` is within `e` of that of `v`
  have hsite : ‖w - v x‖ ≤ e := by
    refine le_trans ?_ hdist
    have := lp.norm_apply_le_norm (p := 2) (by norm_num) (u ((a : ℝ) / (b : ℝ)) - v) x
    rwa [lp.coeFn_sub, Pi.sub_apply] at this
  -- `|u(t, x)| ≤ ‖u(t)‖ = 1`
  have hone : ‖w‖ ≤ 1 := by
    have h1 := lp.norm_apply_le_norm (p := 2) (by norm_num) (u ((a : ℝ) / (b : ℝ))) x
    rwa [OscInt.API.finiteRangeNorm d S h hH _ u hu, hnorm] at h1
  have hlow : ‖P‖ - e ≤ ‖w‖ := by
    have := norm_le_norm_add_norm_sub w (v x)
    rw [← hvx]
    linarith
  have hup : ‖w‖ ≤ ‖P‖ + e := by
    have := norm_le_norm_add_norm_sub' w (v x)
    rw [← hvx]
    linarith
  have hmin : ‖w‖ ≤ min 1 (‖P‖ + e) := le_min hone hup
  refine ⟨hlow, hmin, ?_, ?_⟩
  · exact pow_le_pow_left₀ (le_max_left _ _) (max_le (norm_nonneg _) hlow) 2
  · exact pow_le_pow_left₀ (norm_nonneg _) hmin 2


end OscInt.ChebPropagationAux
