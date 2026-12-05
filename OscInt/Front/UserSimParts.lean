/-
Copyright (c) 2026 Thomas Falk III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Falk III
SPDX-License-Identifier: Apache-2.0
-/
import Blueprint.UserSim
import OscInt.Front.UserSimSanity

/-!
# Batch USIM: the parts U1 to U4

Route `docs/proof-USIM.md` (route referee answered: `review/2026-12-05-USIM-route-answers.md`); blueprint
`Blueprint/UserSim.lean`. U1 and U3 are facts about three Gaussian integers and three offsets; U2 is the kernel's
evaluation of the frozen recurrence; U4 is exact arithmetic about one complex number.
-/

namespace OscInt.UserSimAux

open OscInt.Statements OscInt.Blueprint.UserSim

/-- **U1** The generator `−h_phys` is Hermitian on `{−1, 0, +1}` (the sanity layer's `gen_hermitian`) and equals
`c/D` with `D = 6`. -/
theorem dataFacts : UsimDataFacts := by
  refine ⟨OscInt.API.UserSimSanity.gen_hermitian, ?_⟩
  intro z hz
  simp only [userSimOffsets, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with rfl | rfl | rfl <;>
    simp [userSimPhysHopping, usimC, GaussianInt.toComplex_def'] <;> ring

/-- **U2** `A₈(−1) = 2917798169286576 + 4976296804995312 i`, by the kernel's evaluation of the frozen recurrence. -/
theorem numeratorFacts : UsimNumeratorFacts := by
  unfold UsimNumeratorFacts
  decide

/-- **U3** The mass `Σ (|Re c| + |Im c|)/D = 20/6 = 10/3`. -/
theorem massFacts : UsimMassFacts := by
  unfold UsimMassFacts gaussMass
  rw [← Int.cast_sum]
  have h : (∑ z ∈ userSimOffsets, (|(usimC z).re| + |(usimC z).im| : ℤ)) = 20 := by decide
  rw [h]
  norm_num

/-- **U4** The first two HOP-E clauses at the explicit centre and radius give the six clauses of USER-SIM-1: the
rectangle by outward rounding, the squared modulus from the corners (both lower ends are positive). -/
theorem arithmeticFacts : UsimArithmeticFacts := by
  intro w P r hw
  obtain ⟨hre, him, -⟩ := hw
  have hPre : P.re = 60787461860137 / 551124000000000 := by
    simp only [P, GaussianInt.toComplex_def']
    norm_num [Nat.factorial, Complex.div_re, Complex.normSq_apply]
  have hPim : P.im = 103672850104069 / 551124000000000 := by
    simp only [P, GaussianInt.toComplex_def']
    norm_num [Nat.factorial, Complex.div_im, Complex.normSq_apply]
  have hr : r = 4 / 55801305 := by
    simp only [r, hopRadius]
    norm_num [Nat.factorial, abs_of_pos]
  rw [hPre, hr] at hre
  rw [hPim, hr] at him
  rw [abs_sub_le_iff] at hre him
  have h1 : 110297178 / 1000000000 ≤ w.re := by linarith [hre.2]
  have h2 : w.re ≤ 110297323 / 1000000000 := by linarith [hre.1]
  have h3 : 188111587 / 1000000000 ≤ w.im := by linarith [him.2]
  have h4 : w.im ≤ 188111731 / 1000000000 := by linarith [him.1]
  have hn : ‖w‖ ^ 2 = w.re * w.re + w.im * w.im := by rw [Complex.sq_norm, Complex.normSq_apply]
  refine ⟨h1, h2, h3, h4, ?_, ?_⟩
  · rw [hn]
    have a := mul_le_mul h1 h1 (by norm_num) (by linarith)
    have b := mul_le_mul h3 h3 (by norm_num) (by linarith)
    nlinarith [a, b]
  · rw [hn]
    have a := mul_le_mul h2 h2 (by linarith) (by norm_num)
    have b := mul_le_mul h4 h4 (by linarith) (by norm_num)
    nlinarith [a, b]

end OscInt.UserSimAux
