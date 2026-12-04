/-
Copyright (c) 2026 Thomas Falk III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Falk III
SPDX-License-Identifier: Apache-2.0
-/
import Blueprint.SimEntry
import OscInt.Front.SimEntrySanity

/-!
# Batch SIM: the parts S1 to S4

Route `docs/proof-SIM.md` (route referee answered: `review/2026-12-04-SIM-route-answers.md`); blueprint
`Blueprint/SimEntry.lean`. S1 and S3 are facts about two Gaussian integers and two offsets; S2 is the kernel's
evaluation of the frozen recurrence; S4 is exact arithmetic about one complex number.
-/

namespace OscInt.SimEntryAux

open OscInt.Statements OscInt.Blueprint.SimEntry

/-- **S1** The hopping `1` is Hermitian on `{+1, −1}` and equals `c/D` with `c = 1`, `D = 1`. -/
theorem dataFacts : SimDataFacts := by
  refine ⟨fun z hz => ⟨OscInt.API.SimEntrySanity.neg_mem z hz, by simp⟩, fun z _ => ?_⟩
  simp [simC]

/-- **S3** The rational mass of `c = 1` on two offsets is `2`. -/
theorem massFacts : SimMassFacts := by
  have h : (∑ z ∈ simChainOffsets, (|(simC z).re| + |(simC z).im|)) = 2 := by decide
  rw [SimMassFacts, gaussMass, ← Int.cast_sum, h]
  norm_num

/-- **S2** The Gaussian-integer Taylor numerators at the detector `+1`: `A₂ = 20 i`, `A₈ = 401187357200 i`. -/
theorem numeratorFacts : SimNumeratorFacts := ⟨by decide, by decide⟩

/-- The six clauses of HOP-E with a purely imaginary centre `P = q i`, `q − r ≥ 0` and `q + r ≤ 1`, give the rectangle
around `q i` and the squared-modulus interval `[(q − r)², (q + r)²]`. -/
theorem clauses_of_imaginary (q r : ℝ) (w : ℂ) (hq : 0 ≤ q) (hqr : 0 ≤ q - r) (hq1 : q + r ≤ 1)
    (h : |w.re - ((q : ℂ) * Complex.I).re| ≤ r ∧ |w.im - ((q : ℂ) * Complex.I).im| ≤ r ∧
      ‖(q : ℂ) * Complex.I‖ - r ≤ ‖w‖ ∧ ‖w‖ ≤ min 1 (‖(q : ℂ) * Complex.I‖ + r) ∧
      (max 0 (‖(q : ℂ) * Complex.I‖ - r)) ^ 2 ≤ ‖w‖ ^ 2 ∧
      ‖w‖ ^ 2 ≤ (min 1 (‖(q : ℂ) * Complex.I‖ + r)) ^ 2) :
    |w.re| ≤ r ∧ |w.im - q| ≤ r ∧ (q - r) ^ 2 ≤ ‖w‖ ^ 2 ∧ ‖w‖ ^ 2 ≤ (q + r) ^ 2 := by
  have hre : ((q : ℂ) * Complex.I).re = 0 := by simp
  have him : ((q : ℂ) * Complex.I).im = q := by simp
  have hn : ‖(q : ℂ) * Complex.I‖ = q := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hq]
  rw [hre, him, hn, max_eq_right hqr, min_eq_right hq1, sub_zero] at h
  exact ⟨h.1, h.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩

/-- **S4** From the six HOP-E clauses at the explicit centres and radii to the four clauses of each statement. -/
theorem arithmeticFacts : SimArithmeticFacts := by
  refine ⟨fun w hw => ?_, fun w hw => ?_⟩
  · have hP : GaussianInt.toComplex ⟨0, 20⟩ / ((((10 * 1 : ℕ) : ℂ)) ^ 2 * ((Nat.factorial 2 : ℕ) : ℂ)) =
        ((1 / 10 : ℝ) : ℂ) * Complex.I := by
      rw [GaussianInt.toComplex_def']
      push_cast
      norm_num [Nat.factorial]
      ring
    have hr : hopRadius 2 (((1 : ℤ) : ℝ) / ((10 : ℕ) : ℝ)) 2 = 1 / 750 := by
      norm_num [hopRadius, Nat.factorial, abs_of_pos]
    rw [hP, hr] at hw
    obtain ⟨h1, h2, h3, h4⟩ := clauses_of_imaginary _ _ _ (by norm_num) (by norm_num) (by norm_num) hw
    exact ⟨h1, h2, le_trans (by norm_num) h3, h4.trans (by norm_num)⟩
  · have hP : GaussianInt.toComplex ⟨0, 401187357200⟩ /
        ((((10 * 1 : ℕ) : ℂ)) ^ 8 * ((Nat.factorial 8 : ℕ) : ℂ)) =
        ((143281199 / 1440000000 : ℝ) : ℂ) * Complex.I := by
      rw [GaussianInt.toComplex_def']
      push_cast
      norm_num [Nat.factorial]
      ring
    have hr : hopRadius 2 (((1 : ℤ) : ℝ) / ((10 : ℕ) : ℝ)) 8 = 1 / 708750000000 := by
      norm_num [hopRadius, Nat.factorial, abs_of_pos]
    rw [hP, hr] at hw
    obtain ⟨h1, h2, h3, h4⟩ := clauses_of_imaginary _ _ _ (by norm_num) (by norm_num) (by norm_num) hw
    exact ⟨h1, h2, le_trans (by norm_num) h3, h4.trans (by norm_num)⟩

end OscInt.SimEntryAux
