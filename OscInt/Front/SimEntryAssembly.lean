/-
Copyright (c) 2026 Thomas Falk III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Falk III
SPDX-License-Identifier: Apache-2.0
-/
import Blueprint.SimEntry
import OscInt.Front.FiniteRangePropagationFinal

/-!
# Assembly of batch SIM (route `docs/proof-SIM.md`)

The two frozen statements from the four blueprint parts and the proved HOP-E (`OscInt.API.hopEntry`). The time of
HOP-E is `((1 : ℤ) : ℝ) / ((10 : ℕ) : ℝ)`, rewritten to the frozen `1 / 10`; the solution notion of HOP-E at these
data is `IsSimChainSolution` by unfolding.
-/

namespace OscInt.SimEntryAux

open OscInt.Statements OscInt.Blueprint.SimEntry

theorem time_eq : ((1 : ℤ) : ℝ) / ((10 : ℕ) : ℝ) = 1 / 10 := by norm_num

/-- HOP-E at the data of the batch, degree `N`, detector `+1`, with the mass rewritten by S3. -/
theorem hopEntry_sim (hD : SimDataFacts) (hM : SimMassFacts) (N : ℕ) :
    (∃! u : ℝ → LatticeL2 1, IsSimChainSolution u) ∧
      ∀ u : ℝ → LatticeL2 1, IsSimChainSolution u →
        let P : ℂ := GaussianInt.toComplex (gaussTaylorNum 1 simChainOffsets simC 1 1 10 0 N (fun _ => 1)) /
          (((10 * 1 : ℕ) : ℂ) ^ N * (N.factorial : ℂ))
        let r : ℝ := hopRadius 2 (((1 : ℤ) : ℝ) / ((10 : ℕ) : ℝ)) N
        let w : ℂ := u (1 / 10) (fun _ => 1)
        |w.re - P.re| ≤ r ∧ |w.im - P.im| ≤ r ∧ ‖P‖ - r ≤ ‖w‖ ∧ ‖w‖ ≤ min 1 (‖P‖ + r) ∧
          (max 0 (‖P‖ - r)) ^ 2 ≤ ‖w‖ ^ 2 ∧ ‖w‖ ^ 2 ≤ (min 1 (‖P‖ + r)) ^ 2 := by
  have h := OscInt.API.hopEntry 1 simChainOffsets (fun _ => 1) simC 1 one_pos hD.2 hD.1 1 10 (by norm_num) 0 N
    (fun _ => 1)
  rw [hM] at h
  refine ⟨h.1, fun u hu => ?_⟩
  have hw := h.2 u hu
  rw [time_eq] at hw ⊢
  exact hw

theorem simEntryTwo_of (hD : SimDataFacts) (hN : SimNumeratorFacts) (hM : SimMassFacts)
    (hA : SimArithmeticFacts) : SimEntryTwoStatement := by
  obtain ⟨hex, hall⟩ := hopEntry_sim hD hM 2
  refine ⟨hex, fun u hu => ?_⟩
  have hw := hall u hu
  rw [hN.1] at hw
  exact hA.1 _ hw

theorem simEntryEight_of (hD : SimDataFacts) (hN : SimNumeratorFacts) (hM : SimMassFacts)
    (hA : SimArithmeticFacts) : SimEntryEightStatement := by
  obtain ⟨hex, hall⟩ := hopEntry_sim hD hM 8
  refine ⟨hex, fun u hu => ?_⟩
  have hw := hall u hu
  rw [hN.2] at hw
  exact hA.2 _ hw

end OscInt.SimEntryAux
