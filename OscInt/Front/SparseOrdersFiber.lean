/-
Copyright (c) 2026 Thomas Falk III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Falk III
SPDX-License-Identifier: Apache-2.0
-/

import Blueprint.SparseOrders

namespace OscInt.SparseOrdersAux
open OscInt.Statements OscInt.Blueprint.SparseOrders

/-- The two sums defining the candidate collapse to a multiple of one coordinate. -/
theorem recover {d m : ℕ} {Z : Fin m → Fin d → ℤ} {r : Fin d → ℤ}
    {t : Fin m → ℤ} {L : Fin m → Fin d → ℤ} {b : Fin m → ℤ} {D : ℤ}
    (hi : OrderInverse Z t L b D) (w : Fin m → ℤ) (hw : orderMatches Z r w) :
    orderCandidate r L b D (orderKey t w) = w := by
  funext i
  unfold orderMatches at hw
  have eq : (∑ a, L i a * r a) + b i * orderKey t w = D * w i := by
    simp only [orderKey, ← hw, Finset.mul_sum]
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    calc
      _ = ∑ j, ((∑ a, L i a * Z j a) + b i * t j) * w j := by
        apply Finset.sum_congr rfl
        intro j _
        rw [add_mul, Finset.sum_mul]
        simp only [mul_assoc]
      _ = D * w i := by simp [hi.2, ite_mul]
  rw [orderCandidate, eq, Int.mul_ediv_cancel_left _ hi.1]

/-- O1. Residual and key tests give the converse independently of divisibility. -/
theorem fiberFacts : FiberFacts := by
  intro d m Z r t L b D hi k w
  unfold orderAccept
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨hw, rfl⟩
    rw [recover hi w hw]
    exact ⟨⟨hw, rfl⟩, rfl⟩
  · rintro ⟨h, rfl⟩
    exact h

end OscInt.SparseOrdersAux
