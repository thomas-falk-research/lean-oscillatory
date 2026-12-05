/-
Copyright (c) 2026 Thomas Falk III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Falk III
SPDX-License-Identifier: Apache-2.0
-/
import Blueprint.UserSim
import OscInt.Front.FiniteRangePropagationFinal

/-!
# Assembly of batch USIM (route `docs/proof-USIM.md`)

The frozen statement from the four blueprint parts and the proved HOP-E (`OscInt.API.hopEntry`). The time of HOP-E is
`((1 : ℤ) : ℝ) / ((5 : ℕ) : ℝ)`, rewritten to the frozen `1 / 5`; the solution notion of HOP-E at these data is
`IsUserSimSolution` by unfolding.
-/

namespace OscInt.UserSimAux

open OscInt.Statements OscInt.Blueprint.UserSim

theorem time_eq : ((1 : ℤ) : ℝ) / ((5 : ℕ) : ℝ) = 1 / 5 := by norm_num

/-- HOP-E at the data of the batch, degree `N`, detector `−1`, with the mass rewritten by U3. -/
theorem hopEntry_usim (hD : UsimDataFacts) (hM : UsimMassFacts) (N : ℕ) :
    (∃! u : ℝ → LatticeL2 1, IsUserSimSolution u) ∧
      ∀ u : ℝ → LatticeL2 1, IsUserSimSolution u →
        let P : ℂ := GaussianInt.toComplex
            (gaussTaylorNum 1 userSimOffsets usimC 6 1 5 (fun _ => -2) N (fun _ => -1)) /
          (((5 * 6 : ℕ) : ℂ) ^ N * (N.factorial : ℂ))
        let r : ℝ := hopRadius (10 / 3) (((1 : ℤ) : ℝ) / ((5 : ℕ) : ℝ)) N
        let w : ℂ := u (1 / 5) (fun _ => -1)
        |w.re - P.re| ≤ r ∧ |w.im - P.im| ≤ r ∧ ‖P‖ - r ≤ ‖w‖ ∧ ‖w‖ ≤ min 1 (‖P‖ + r) ∧
          (max 0 (‖P‖ - r)) ^ 2 ≤ ‖w‖ ^ 2 ∧ ‖w‖ ^ 2 ≤ (min 1 (‖P‖ + r)) ^ 2 := by
  have h := OscInt.API.hopEntry 1 userSimOffsets (fun z => -userSimPhysHopping z) usimC 6 (by norm_num) hD.2 hD.1
    1 5 (by norm_num) (fun _ => -2) N (fun _ => -1)
  rw [hM] at h
  refine ⟨h.1, fun u hu => ?_⟩
  have hw := h.2 u hu
  rw [time_eq] at hw ⊢
  exact hw

theorem userSimOne_of (hD : UsimDataFacts) (hN : UsimNumeratorFacts) (hM : UsimMassFacts)
    (hA : UsimArithmeticFacts) : UserSimOneStatement := by
  obtain ⟨hex, hall⟩ := hopEntry_usim hD hM 8
  refine ⟨hex, fun u hu => ?_⟩
  have hw := hall u hu
  rw [hN] at hw
  exact hA _ hw

end OscInt.UserSimAux
