/-
Copyright (c) 2026 Thomas Falk III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Falk III
SPDX-License-Identifier: Apache-2.0
-/
import Blueprint.FiniteRange
import OscInt.Front.FiniteRangeDeriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Batch FRG, part F-norm: solutions of a symmetric operator keep their norm

Route `docs/proof-FRG.md` (row F-norm); interfaces `Blueprint/FiniteRange.lean`. Proves `NormFacts`: the derivative of
`⟨u t, u t⟩` is `⟨u, iAu⟩ + ⟨iAu, u⟩ = i⟨u, Au⟩ − i⟨Au, u⟩ = 0` by symmetry (`HasDerivAt.inner`), so it is
constant (`is_const_of_deriv_eq_zero`), and `⟨g, g⟩ = ‖g‖²` (`inner_self_eq_norm_sq_to_K`).
-/

noncomputable section

namespace OscInt.FiniteRangeAux

open OscInt.Statements OscInt.Blueprint.FiniteRange

/-- For a symmetric `A` with the coordinate formula, `t ↦ ⟨u t, u t⟩` has derivative zero. -/
theorem inner_self_solution_hasDerivAt (d : ℕ) (S : Finset (Fin d → ℤ)) (h : (Fin d → ℤ) → ℂ)
    (A : LatticeL2 d →L[ℂ] LatticeL2 d) (hA : IsHopOp d S h A)
    (hsym : ∀ g g' : LatticeL2 d, inner ℂ (A g) g' = inner ℂ g (A g')) (f : LatticeL2 d) (u : ℝ → LatticeL2 d)
    (hu : IsFiniteRangeSolution d S h f u) (s : ℝ) :
    HasDerivAt (fun t => inner ℂ (u t) (u t)) 0 s := by
  have hd := solution_hasDerivAt d S h A hA f u hu s
  convert hd.inner ℂ hd using 1
  -- `⟨u, I • Au⟩ + ⟨I • Au, u⟩ = I ⟨u, Au⟩ + conj I ⟨u, Au⟩ = 0`.
  rw [show (Complex.I • A) (u s) = Complex.I • A (u s) from rfl, inner_smul_right, inner_smul_left, hsym,
    Complex.conj_I]
  ring

/-- **F-norm**, the exact blueprint type. -/
theorem normFacts : NormFacts := by
  intro d S h A hA hsym f u hu t
  have hd := inner_self_solution_hasDerivAt d S h A hA hsym f u hu
  have hc := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) t 0
  simp only [hu.1, inner_self_eq_norm_sq_to_K] at hc
  have hc' : ‖u t‖ ^ 2 = ‖f‖ ^ 2 := by exact_mod_cast hc
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 hc'

end OscInt.FiniteRangeAux
