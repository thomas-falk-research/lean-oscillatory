/-
Copyright (c) 2026 Thomas Falk III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Falk III
SPDX-License-Identifier: Apache-2.0
-/
import OscInt.Front.FiniteRangeStencil
import OscInt.Front.LatticeGroupFourierStencil

/-!
# Batch FRG, part F-conv (2/4): the Fourier form of the stencils

Route `docs/proof-FRG.md`, row F-conv. `c_k(n) = (2π)^{−d} ∫_{[−π,π]^d} P(k)^k e^{i n·k} dk` with the symbol
`P = hopSymbol`: the base case is the orthogonality of the characters on the box (`coefficient_zero` of batch LS),
the step is `H e_k = P(k) e_k` for the character `e_k(n) = e^{i n·k}` and the linearity of the integral over the
finite offset set. Generalises `LatticeGroupFourierStencil.lean` from the cosine symbol.
-/

namespace OscInt.FiniteRangeAux.Conv

open OscInt.Statements OscInt.Blueprint.FiniteRange OscInt.LatticeFourierAux MeasureTheory

/-- The Fourier coefficient `(2π)^{−d} ∫_{[−π,π]^d} P(k)^n e^{i z·k} dk`. -/
noncomputable def hopCoef (d : ℕ) (S : Finset (Fin d → ℤ)) (h : (Fin d → ℤ) → ℂ) (n : ℕ) (z : Fin d → ℤ) : ℂ :=
  (((2 * Real.pi) ^ d : ℝ)⁻¹ : ℂ) * ∫ k in hypercubeBox d, hopSymbol d S h k ^ n * character d z k

variable {d : ℕ} {S : Finset (Fin d → ℤ)} {h : (Fin d → ℤ) → ℂ}

theorem hopSymbol_eq (k : Fin d → ℝ) : hopSymbol d S h k = ∑ z ∈ S, h z * character d (-z) k := by
  unfold hopSymbol character
  refine Finset.sum_congr rfl fun z _ => ?_
  congr 2
  simp [Finset.sum_neg_distrib, neg_mul]

theorem hop_character (k : Fin d → ℝ) (z : Fin d → ℤ) :
    hopApply d S h (fun w => character d w k) z = hopSymbol d S h k * character d z k := by
  rw [hopSymbol_eq, Finset.sum_mul]
  unfold hopApply
  refine Finset.sum_congr rfl fun s _ => ?_
  show h s * character d (z - s) k = _
  rw [sub_eq_add_neg, character_add]
  ring

theorem hopSymbol_continuous : Continuous (hopSymbol d S h) := by
  unfold hopSymbol
  fun_prop

theorem hop_term_integrable (n : ℕ) (z : Fin d → ℤ) :
    IntegrableOn (fun k => hopSymbol d S h k ^ n * character d z k) (hypercubeBox d) := by
  apply ContinuousOn.integrableOn_compact (box_compact d)
  have hP := hopSymbol_continuous (S := S) (h := h)
  unfold character
  fun_prop

theorem hop_integral_succ (n : ℕ) (z : Fin d → ℤ) :
    (∫ k in hypercubeBox d, hopSymbol d S h k ^ (n + 1) * character d z k) =
      ∑ s ∈ S, h s * ∫ k in hypercubeBox d, hopSymbol d S h k ^ n * character d (z - s) k := by
  have hfun : (fun k => hopSymbol d S h k ^ (n + 1) * character d z k) =
      fun k => ∑ s ∈ S, h s * (hopSymbol d S h k ^ n * character d (z - s) k) := by
    funext k
    rw [pow_succ, mul_assoc, ← hop_character, hopApply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => by ring
  rw [hfun, integral_finsetSum _ (fun s _ => (hop_term_integrable n (z - s)).const_mul (h s))]
  exact Finset.sum_congr rfl fun s _ => integral_const_mul _ _

theorem hopCoef_zero (z : Fin d → ℤ) : hopCoef d S h 0 z = if z = 0 then 1 else 0 := by
  rw [← coefficient_zero d z]
  unfold hopCoef coefficient
  simp only [pow_zero, one_mul]

theorem hopCoef_succ (n : ℕ) (z : Fin d → ℤ) :
    hopCoef d S h (n + 1) z = hopApply d S h (hopCoef d S h n) z := by
  unfold hopCoef hopApply
  rw [hop_integral_succ, Finset.mul_sum]
  exact Finset.sum_congr rfl fun s _ => by ring

theorem hopStencil_fourier (n : ℕ) (z : Fin d → ℤ) : hopStencil d S h n z = hopCoef d S h n z := by
  classical
  induction n generalizing z with
  | zero =>
      rw [hopCoef_zero]
      rfl
  | succ n ih =>
      rw [hopStencil_succ, hopCoef_succ, show hopStencil d S h n = hopCoef d S h n from funext ih]

end OscInt.FiniteRangeAux.Conv
