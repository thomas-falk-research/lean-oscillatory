/-
Copyright (c) 2026 Thomas Falk III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Falk III
SPDX-License-Identifier: Apache-2.0
-/
import OscInt.Front.FiniteRangeSeries
import OscInt.Front.LatticeGroupConv

/-!
# Batch FRG, part F-conv (4/4): the solution is the convolution with the kernel

Route `docs/proof-FRG.md`, row F-conv; interfaces `Blueprint/FiniteRange.lean`. Proves `KernelConvFacts`:
`exp(t · iA) f (x) = Σ_n (it)^n/n! (A^n f)(x) = Σ_n Σ_y (it)^n/n! c_n(x − y) f(y)`, and the double series is
absolutely convergent (`Σ_n Σ_y |…| ≤ Σ_n (M|t|)^n/n! ‖f‖`), so the two sums exchange and the column sums are
`G(t, x − y) f(y)` (`FiniteRangeSeries.lean`). Generalises `LatticeGroupConv.lean`; the operator series and the
evaluation at a site are batch LS's `exp_coordinate_series`, which holds for any operator. The Hermitian hypothesis
of the proposition is not used (route, finding K-b).
-/

namespace OscInt.FiniteRangeAux.Conv

open OscInt.Statements OscInt.Blueprint.FiniteRange OscInt.LatticeStencilAux OscInt.LatticeConvAux

/-- The term `(it)^n/n! c_n(x − y) f(y)` of the double series. -/
noncomputable def hopDoubleTerm (d : ℕ) (S : Finset (Fin d → ℤ)) (h : (Fin d → ℤ) → ℂ) (f : LatticeL2 d) (t : ℝ)
    (x : Fin d → ℤ) (n : ℕ) (y : Fin d → ℤ) : ℂ :=
  seriesCoefficient t n * (hopStencil d S h n (x - y) * f y)

variable {d : ℕ} {S : Finset (Fin d → ℤ)} {h : (Fin d → ℤ) → ℂ}

theorem hopDouble_row_summable (f : LatticeL2 d) (t : ℝ) (x : Fin d → ℤ) (n : ℕ) :
    Summable (fun y => ‖hopDoubleTerm d S h f t x n y‖) := by
  simpa only [hopDoubleTerm, norm_mul] using
    (convolution_norm_summable (hopStencil_l1 (S := S) (h := h) n).1 f x).mul_left ‖seriesCoefficient t n‖

theorem hopDouble_row_bound (f : LatticeL2 d) (t : ℝ) (x : Fin d → ℤ) (n : ℕ) :
    ∑' y, ‖hopDoubleTerm d S h f t x n y‖ ≤ ((hopMass d S h * |t|) ^ n / n.factorial) * ‖f‖ := by
  simp only [hopDoubleTerm, norm_mul (seriesCoefficient t n), tsum_mul_left]
  have hrow := convolution_norm_bound (hopStencil_l1 (S := S) (h := h) n).1 f x
  have hL := mul_le_mul_of_nonneg_right (hopStencil_l1 (S := S) (h := h) n).2 (norm_nonneg f)
  have hb := mul_le_mul_of_nonneg_left (hrow.trans hL) (norm_nonneg (seriesCoefficient t n))
  refine hb.trans_eq ?_
  rw [coefficient_norm, mul_pow]
  ring

theorem hopDouble_norm_summable (f : LatticeL2 d) (t : ℝ) (x : Fin d → ℤ) :
    Summable (fun p : ℕ × (Fin d → ℤ) => ‖hopDoubleTerm d S h f t x p.1 p.2‖) := by
  refine (summable_prod_of_nonneg (fun _ => norm_nonneg _)).2 ⟨hopDouble_row_summable f t x, ?_⟩
  exact Summable.of_nonneg_of_le (fun n => tsum_nonneg (fun _ => norm_nonneg _))
    (hopDouble_row_bound f t x) ((Real.summable_pow_div_factorial (hopMass d S h * |t|)).mul_right ‖f‖)

theorem hopKernel_column_hasSum (f : LatticeL2 d) (t : ℝ) (x y : Fin d → ℤ) :
    HasSum (fun n => hopDoubleTerm d S h f t x n y) (hopKernel d S h t (x - y) * f y) := by
  simpa only [hopDoubleTerm, seriesCoefficient, mul_assoc] using (hopKernel_hasSum t (x - y)).mul_right (f y)

theorem hopKernel_conv_summable (f : LatticeL2 d) (t : ℝ) (x : Fin d → ℤ) :
    Summable (fun y => ‖hopKernel d S h t (x - y) * f y‖) := by
  have hnorm := hopDouble_norm_summable (S := S) (h := h) f t x
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun y => ?_) hnorm.prod_symm.prod
  rw [← (hopKernel_column_hasSum f t x y).tsum_eq]
  exact norm_tsum_le_tsum_norm (hnorm.prod_symm.prod_factor y)

theorem hopExp_conv (A : LatticeL2 d →L[ℂ] LatticeL2 d) (hA : IsHopOp d S h A) (f : LatticeL2 d) (t : ℝ)
    (x : Fin d → ℤ) :
    NormedSpace.exp (t • (Complex.I • A)) f x = ∑' y, hopKernel d S h t (x - y) * f y := by
  have hdouble : Summable (Function.uncurry (hopDoubleTerm d S h f t x)) :=
    (hopDouble_norm_summable f t x).of_norm
  calc NormedSpace.exp (t • (Complex.I • A)) f x =
        ∑' n, seriesCoefficient t n * ((A ^ n) f x) := (exp_coordinate_series d A f t x).tsum_eq.symm
    _ = ∑' n, ∑' y, hopDoubleTerm d S h f t x n y := by
      refine tsum_congr fun n => ?_
      rw [hopStencil_conv A hA n f x, ← tsum_mul_left]
      rfl
    _ = ∑' y, ∑' n, hopDoubleTerm d S h f t x n y := hdouble.tsum_comm.symm
    _ = ∑' y, hopKernel d S h t (x - y) * f y :=
      tsum_congr fun y => (hopKernel_column_hasSum f t x y).tsum_eq

end OscInt.FiniteRangeAux.Conv

namespace OscInt.FiniteRangeAux

open OscInt.Blueprint.FiniteRange

/-- **F-conv** The coordinates of `exp(t · iA) f` are the kernel convolution, absolutely convergent. -/
theorem kernelConvFacts : KernelConvFacts := fun _ _ _ _ A hA f t x =>
  ⟨Conv.hopKernel_conv_summable f t x, Conv.hopExp_conv A hA f t x⟩

end OscInt.FiniteRangeAux
