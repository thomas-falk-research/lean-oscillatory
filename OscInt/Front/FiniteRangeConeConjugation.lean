/-
Copyright (c) 2026 Thomas Falk III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Falk III
SPDX-License-Identifier: Apache-2.0
-/
import Blueprint.FiniteRangeCone
import OscInt.Front.FiniteRangeConeSanity

/-!
# Batch CONE, part K1: conjugation of the hopping by the weight

Route `docs/proof-CONE.md`, part K1; interface `Blueprint/FiniteRangeCone.lean` (`ConjugationFacts`). One step:
`(H_q (w(· − y) g))(x) = Σ_{z ∈ S} h(z) w(z) w(x − z − y) g(x − z) = w(x − y) (H g)(x)`, by `w(a + b) = w(a) w(b)`
(`coneWeight_add`) with `x − y = z + (x − z − y)`; then induction on the number of steps. `hopApply` is a finite sum,
so `g` is an arbitrary coordinate function.
-/

namespace OscInt.FiniteRangeConeAux

open OscInt.Statements OscInt.Blueprint.FiniteRangeCone OscInt.API.FiniteRangeConeSanity

/-- One step of the conjugated hopping on a weighted function. -/
theorem hopApply_coneHopping_weighted (d : ℕ) (S : Finset (Fin d → ℤ)) (h : (Fin d → ℤ) → ℂ) (q : Fin d → ℝ)
    (hq : ∀ j, 0 < q j) (y : Fin d → ℤ) (g : (Fin d → ℤ) → ℂ) (x : Fin d → ℤ) :
    hopApply d S (coneHopping d h q) (fun s => ((coneWeight d q (s - y) : ℝ) : ℂ) * g s) x =
      ((coneWeight d q (x - y) : ℝ) : ℂ) * hopApply d S h g x := by
  rw [hopApply, hopApply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  have hw : coneWeight d q (x - y) = coneWeight d q z * coneWeight d q (x - z - y) := by
    rw [← coneWeight_add d q hq]
    congr 1
    abel
  rw [coneHopping, hw, Complex.ofReal_mul]
  ring

/-- **K1**, the exact blueprint type. -/
theorem conjugationFacts : ConjugationFacts := by
  intro d S h q hq y g k
  induction k with
  | zero => intro x; rfl
  | succ k ih =>
    intro x
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', funext ih]
    exact hopApply_coneHopping_weighted d S h q hq y _ x

end OscInt.FiniteRangeConeAux
