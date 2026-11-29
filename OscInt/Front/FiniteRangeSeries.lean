/-
Copyright (c) 2026 Thomas Falk III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Falk III
SPDX-License-Identifier: Apache-2.0
-/
import OscInt.Front.FiniteRangeFourier
import OscInt.Front.LatticeGroupSeries

/-!
# Batch FRG, part F-conv (3/4): the kernel as a power series in the stencils

Route `docs/proof-FRG.md`, row F-conv. `G(t, z) = Σ_k (it)^k/k! c_k(z)`: the exponential series of `e^{itP(k)}` is
integrated term by term over the box (dominated convergence for series, `|P| ≤ M` on the box), and each term is the
Fourier form of `c_k` (`FiniteRangeFourier.lean`). Generalises `LatticeGroupSeries.lean` from the cosine symbol.
-/

namespace OscInt.FiniteRangeAux.Conv

open OscInt.Statements OscInt.Blueprint.FiniteRange OscInt.LatticeFourierAux MeasureTheory

/-- The term `(it)^n/n! P(k)^n e^{i z·k}` of the exponential series of the kernel integrand. -/
noncomputable def hopSeriesTerm (d : ℕ) (S : Finset (Fin d → ℤ)) (h : (Fin d → ℤ) → ℂ) (t : ℝ) (z : Fin d → ℤ)
    (n : ℕ) (k : Fin d → ℝ) : ℂ :=
  ((Complex.I * t) ^ n / n.factorial) * hopSymbol d S h k ^ n * character d z k

variable {d : ℕ} {S : Finset (Fin d → ℤ)} {h : (Fin d → ℤ) → ℂ}

theorem hopSymbol_norm_le (k : Fin d → ℝ) : ‖hopSymbol d S h k‖ ≤ hopMass d S h := by
  rw [hopSymbol_eq]
  unfold hopMass
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun z _ => ?_)
  have hc : ‖character d (-z) k‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  rw [norm_mul, hc, mul_one]

theorem hopSeriesTerm_norm_le (t : ℝ) (z : Fin d → ℤ) (n : ℕ) (k : Fin d → ℝ) :
    ‖hopSeriesTerm d S h t z n k‖ ≤ (hopMass d S h * |t|) ^ n / n.factorial := by
  have hchar : ‖character d z k‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have he : ‖hopSeriesTerm d S h t z n k‖ = (|t| * ‖hopSymbol d S h k‖) ^ n / n.factorial := by
    simp only [hopSeriesTerm, norm_mul, norm_div, norm_pow, Complex.norm_I,
      Complex.norm_real, Real.norm_eq_abs, one_mul, hchar, mul_one, Complex.norm_natCast]
    rw [mul_pow]
    ring
  rw [he]
  have hb : |t| * ‖hopSymbol d S h k‖ ≤ hopMass d S h * |t| := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (hopSymbol_norm_le k) (abs_nonneg t)
  gcongr

theorem hopSeriesTerm_hasSum (t : ℝ) (z : Fin d → ℤ) (k : Fin d → ℝ) :
    HasSum (fun n => hopSeriesTerm d S h t z n k)
      (Complex.exp ((Complex.I * t) * hopSymbol d S h k) * character d z k) := by
  have he := (NormedSpace.expSeries_div_hasSum_exp ((Complex.I * t) * hopSymbol d S h k)).mul_right
    (character d z k)
  rw [← Complex.exp_eq_exp_ℂ] at he
  convert he using 1
  funext n
  simp only [hopSeriesTerm, mul_pow]
  ring

theorem hopSeriesTerm_integrable (t : ℝ) (z : Fin d → ℤ) (n : ℕ) :
    IntegrableOn (hopSeriesTerm d S h t z n) (hypercubeBox d) := by
  have hi : IntegrableOn (fun k => ((Complex.I * t) ^ n / n.factorial) *
      (hopSymbol d S h k ^ n * character d z k)) (hypercubeBox d) :=
    (hop_term_integrable n z).const_mul _
  convert hi using 1
  funext k
  simp only [hopSeriesTerm, mul_assoc]

theorem hop_integral_series_hasSum (t : ℝ) (z : Fin d → ℤ) :
    HasSum (fun n => ∫ k in hypercubeBox d, hopSeriesTerm d S h t z n k)
      (∫ k in hypercubeBox d, Complex.exp ((Complex.I * t) * hopSymbol d S h k) * character d z k) := by
  let _ : IsFiniteMeasure (volume.restrict (hypercubeBox d)) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using (box_compact d).measure_lt_top⟩
  refine hasSum_integral_of_dominated_convergence
    (fun n (_ : Fin d → ℝ) => (hopMass d S h * |t|) ^ n / n.factorial)
    (fun n => (hopSeriesTerm_integrable t z n).aestronglyMeasurable)
    (fun n => Filter.Eventually.of_forall (hopSeriesTerm_norm_le t z n))
    (Filter.Eventually.of_forall fun _ => Real.summable_pow_div_factorial (hopMass d S h * |t|))
    (integrable_const _) (Filter.Eventually.of_forall (hopSeriesTerm_hasSum t z))

theorem hopKernel_integral (t : ℝ) (z : Fin d → ℤ) :
    hopKernel d S h t z = (((2 * Real.pi) ^ d : ℝ)⁻¹ : ℂ) *
      ∫ k in hypercubeBox d, Complex.exp ((Complex.I * t) * hopSymbol d S h k) * character d z k := by
  unfold hopKernel
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
  simp only [character]
  rw [← Complex.exp_add]
  congr 1
  ring

theorem hopKernel_hasSum (t : ℝ) (z : Fin d → ℤ) :
    HasSum (fun n : ℕ => ((Complex.I * t) ^ n / n.factorial) * hopStencil d S h n z) (hopKernel d S h t z) := by
  have hs := (hop_integral_series_hasSum (S := S) (h := h) t z).mul_left (((2 * Real.pi) ^ d : ℝ)⁻¹ : ℂ)
  rw [← hopKernel_integral] at hs
  convert hs using 1
  funext n
  rw [hopStencil_fourier, hopCoef]
  have hf : (fun k => hopSeriesTerm d S h t z n k) = fun k =>
      ((Complex.I * t) ^ n / n.factorial) * (hopSymbol d S h k ^ n * character d z k) := by
    funext k
    simp only [hopSeriesTerm, mul_assoc]
  rw [hf, integral_const_mul]
  ring

end OscInt.FiniteRangeAux.Conv
