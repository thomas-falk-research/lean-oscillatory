/-
Copyright (c) 2026 Thomas Falk III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Falk III
SPDX-License-Identifier: Apache-2.0
-/
import OscInt.Statements.SparseReading
import OscInt.Front.SparseSeriesSanity

/-!
# SPARSE-READ controls, and supplementary tests of TAIL and BOX

All uses of a proposed conclusion here are conditional. Each extreme of each coordinate
is exercised, including the endpoints of the disk. The new controls leave the first
control file untouched.
-/

namespace OscInt.API.SparseReadingSanity

open OscInt.Statements

theorem arbitrary_reading (hs : SparseReadStatement)
    (p : ℕ) (R I P : ℤ × ℤ) (C w : ℂ) (r : ℝ) (fits : SparseFits p R I P C r)
    (hw : ‖w‖ ≤ 1) (hr : |w.re - C.re| ≤ r) (hi : |w.im - C.im| ≤ r) :
    SparseReading p R w.re ∧ SparseReading p I w.im ∧ SparseReading p P (‖w‖ ^ 2) :=
  hs p R I P C r fits w ⟨hw, hr, hi⟩

theorem outside_disk : ¬ SparseNear 1 1 2 := by norm_num [SparseNear]
theorem misses_real : ¬ SparseNear 1 (1/3) 0 := by norm_num [SparseNear]
theorem misses_imag : ¬ SparseNear Complex.I (1/7) 0 := by norm_num [SparseNear]

theorem near_corner :
    SparseNear ⟨3/10,-2/5⟩ (1/10000) ⟨3001/10000,-4001/10000⟩ := by
  refine ⟨?_, by norm_num, by norm_num⟩
  rw [← sq_le_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm, Complex.normSq_apply]
  norm_num

theorem signed_corner :
    SparseFits 2 (299900,300100) (-400100,-399900) (249860,250141)
      ⟨3/10,-2/5⟩ (1/10000) := by
  norm_num [SparseFits, SparseCover, SparseSpan, sparseScale, max_def, min_def, abs_eq_max_neg]

theorem missing_imag_abs :
    ¬ SparseFits 2 (299900,300100) (-400100,-399900) (249860,249981)
      ⟨3/10,-2/5⟩ (1/10000) := by
  intro h
  have a := h.2.2.2.2.2.2.2.2.2
  norm_num [sparseScale, min_def, abs_eq_max_neg, max_def] at a

theorem read_corner (hs : SparseReadStatement) :
    let w : ℂ := ⟨3001/10000,-4001/10000⟩
    SparseReading 2 (299900,300100) w.re ∧ SparseReading 2 (-400100,-399900) w.im ∧
      SparseReading 2 (249860,250141) (‖w‖ ^ 2) :=
  hs _ _ _ _ _ _ signed_corner _ near_corner

theorem box_corner (hs : SparseBoxStatement) :
    let w : ℂ := ⟨3001/10000,-4001/10000⟩
    SparseContains 2 (299900,300100) w.re ∧ SparseContains 2 (-400100,-399900) w.im ∧
      SparseContains 2 (249860,250141) (‖w‖ ^ 2) :=
  hs _ _ _ _ _ _ signed_corner _ near_corner.1 near_corner.2.1 near_corner.2.2

theorem odd_midpoint :
    SparseReading 2 (-200001,-200000) (-1/5) ∧
    ¬ SparseReading 2 (-200001,-200000) (-199999/1000000) := by
  norm_num [SparseReading, SparseContains, sparseScale]

theorem full_span :
    SparseReading 1 (-5000,5000) (1/20) ∧ ¬ SparseReading 1 (-5000,5001) (1/20) := by
  norm_num [SparseReading, SparseContains, sparseScale]

theorem unsupported_precision :
    ¬ SparseFits 0 (0,0) (0,0) (0,0) 0 0 ∧ ¬ SparseFits 19 (0,0) (0,0) (0,0) 0 0 := by
  constructor
  · intro h; have a := h.1; norm_num at a
  · intro h; have a := h.2.1; norm_num at a

theorem exact_zero_high_precision (hs : SparseReadStatement) :
    SparseReading 18 (0,0) 0 := by
  have fits : SparseFits 18 (0,0) (0,0) (0,0) 0 0 := by
    norm_num [SparseFits, SparseCover, SparseSpan, sparseScale]
  exact (hs _ _ _ _ _ _ fits 0 (by norm_num [SparseNear])).1

theorem crossing_imag (hs : SparseReadStatement) :
    SparseReading 2 (249900,250101) (‖(⟨1/2,0⟩ : ℂ)‖ ^ 2) := by
  have fits : SparseFits 2 (499900,500100) (-150,50) (249900,250101)
      ⟨1/2,-1/20000⟩ (1/10000) := by
    norm_num [SparseFits, SparseCover, SparseSpan, sparseScale, max_def, min_def, abs_eq_max_neg]
  have hw : SparseNear ⟨1/2,-1/20000⟩ (1/10000) ⟨1/2,0⟩ := by
    refine ⟨?_, by norm_num, by norm_num⟩
    rw [← sq_le_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm, Complex.normSq_apply]
    norm_num
  exact (hs _ _ _ _ _ _ fits _ hw).2.2

theorem equal_coordinates (hs : SparseReadStatement) :
    SparseReading 2 (500000,500000) (‖(⟨-1/2,-1/2⟩ : ℂ)‖ ^ 2) := by
  have fits : SparseFits 2 (-500000,-500000) (-500000,-500000) (500000,500000)
      ⟨-1/2,-1/2⟩ 0 := by
    norm_num [SparseFits, SparseCover, SparseSpan, sparseScale, max_def, min_def, abs_eq_max_neg]
  have hw : SparseNear ⟨-1/2,-1/2⟩ 0 ⟨-1/2,-1/2⟩ := by
    refine ⟨?_, by norm_num, by norm_num⟩
    rw [← sq_le_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm, Complex.normSq_apply]
    norm_num
  exact (hs _ _ _ _ _ _ fits _ hw).2.2

theorem left_clip (hs : SparseReadStatement) :
    SparseReading 2 (-1000000,-999900) ((-1) : ℂ).re := by
  have fits : SparseFits 2 (-1000000,-999900) (-100,100) (999800,1000000) (-1) (1/10000) := by
    norm_num [SparseFits, SparseCover, SparseSpan, sparseScale, max_def, min_def, abs_eq_max_neg]
  exact (hs _ _ _ _ _ _ fits (-1) (by norm_num [SparseNear])).1

theorem left_bite :
    ¬ SparseFits 2 (0,0) (-100,100) (999800,1000000) (-1) (1/10000) := by
  intro h
  have a := h.2.2.2.2.2.1.2.1
  norm_num [sparseScale, max_def] at a

theorem right_clip (hs : SparseReadStatement) :
    SparseReading 2 (999900,1000000) (1 : ℂ).re := by
  have fits : SparseFits 2 (999900,1000000) (-100,100) (999800,1000000) 1 (1/10000) := by
    norm_num [SparseFits, SparseCover, SparseSpan, sparseScale, max_def, min_def, abs_eq_max_neg]
  exact (hs _ _ _ _ _ _ fits 1 (by norm_num [SparseNear])).1

theorem right_bite :
    ¬ SparseFits 2 (0,0) (-100,100) (999800,1000000) 1 (1/10000) := by
  intro h
  have a := h.2.2.2.2.2.1.2.2
  norm_num [sparseScale, min_def] at a

theorem bottom_clip (hs : SparseReadStatement) :
    SparseReading 2 (-1000000,-999900) ((-Complex.I) : ℂ).im := by
  have fits : SparseFits 2 (-100,100) (-1000000,-999900) (999800,1000000) (-Complex.I) (1/10000) := by
    norm_num [SparseFits, SparseCover, SparseSpan, sparseScale, max_def, min_def, abs_eq_max_neg]
  exact (hs _ _ _ _ _ _ fits (-Complex.I) (by norm_num [SparseNear])).2.1

theorem bottom_bite :
    ¬ SparseFits 2 (-100,100) (0,0) (999800,1000000) (-Complex.I) (1/10000) := by
  intro h
  have a := h.2.2.2.2.2.2.1.2.1
  norm_num [sparseScale, max_def] at a

theorem top_clip (hs : SparseReadStatement) :
    SparseReading 2 (999900,1000000) (Complex.I : ℂ).im := by
  have fits : SparseFits 2 (-100,100) (999900,1000000) (999800,1000000) Complex.I (1/10000) := by
    norm_num [SparseFits, SparseCover, SparseSpan, sparseScale, max_def, min_def, abs_eq_max_neg]
  exact (hs _ _ _ _ _ _ fits Complex.I (by norm_num [SparseNear])).2.1

theorem top_bite :
    ¬ SparseFits 2 (-100,100) (0,0) (999800,1000000) Complex.I (1/10000) := by
  intro h
  have a := h.2.2.2.2.2.2.1.2.2
  norm_num [sparseScale, min_def] at a

/-- The two rows have different phases. Both row errors point in the same direction. -/
theorem two_orders (hs : SparseTailStatement) :
    let S : Finset ℤ := {-1,1}
    let f : ℤ → ℂ := fun k => if k ∈ S then 1 else 0
    let A : ℤ → Fin 2 → ℂ := fun k j =>
      if k = -1 then (if j = 0 then Complex.I else -Complex.I) else -1
    let B : ℤ → Fin 2 → ℂ := fun k j => A k j * (101/100)
    Summable f ∧ ‖(∑' k, f k) - ∑ k ∈ S, ∏ j, B k j‖ ≤ 201/5000 := by
  intro S f A B
  have hw : SparseWindow 2 1 300 S f A B := by
    refine ⟨by norm_num, ?_, ?_, ?_⟩
    · simp [S]
    · intro k _
      simp only [f, A, Fin.prod_univ_two]
      by_cases hk : k = -1 <;> simp [hk]
    · intro k _ j
      have hn : ‖A k j‖ = 1 := by
        unfold A
        split_ifs <;> simp
      refine ⟨hn.le, ?_⟩
      have e : A k j - B k j = -(A k j / 100) := by unfold B; ring
      rw [e, norm_neg, norm_div, hn]
      norm_num
  have he : SparseExterior 1 0 f := by
    refine ⟨by norm_num, by norm_num, ?_⟩
    intro k hk
    have out : k ∉ S := fun h => (not_le.mpr hk) (hw.2.1 k h)
    simp only [f, ite_eq_right out, norm_zero]
    positivity
  have h := hs _ _ _ _ _ _ _ _ hw he
  have hc : S.card = 2 := by decide
  rw [hc] at h
  norm_num [Nat.factorial] at h ⊢
  exact h

end OscInt.API.SparseReadingSanity
