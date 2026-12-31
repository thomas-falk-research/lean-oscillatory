/-
Copyright (c) 2026 Thomas Falk III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Falk III
SPDX-License-Identifier: Apache-2.0
-/
import Blueprint.SparseSeries

namespace OscInt.SparseSeriesAux

open OscInt.Statements OscInt.Blueprint.SparseSeries

/-- One signed component, including the case in which its error interval crosses zero. -/
theorem coordinateBounds {a v r : ℝ} (hu : |v| ≤ 1) (he : |v - a| ≤ r) :
    (max (-1) (a - r) ≤ v ∧ v ≤ min 1 (a + r)) ∧
    (max 0 (|a| - r)) ^ 2 ≤ v ^ 2 ∧ v ^ 2 ≤ (|a| + r) ^ 2 := by
  have hd := abs_le.mp ((abs_abs_sub_abs_le v a).trans he)
  have hl : max 0 (|a| - r) ≤ |v| := max_le (abs_nonneg _) (by linarith [hd.1])
  have hh : |v| ≤ |a| + r := by linarith [hd.2]
  obtain ⟨lo, hi⟩ := abs_le.mp hu
  obtain ⟨el, eh⟩ := abs_le.mp he
  refine ⟨⟨max_le lo (by linarith), le_min hi (by linarith)⟩, ?_, ?_⟩
  · simpa only [sq_abs] using
      (sq_le_sq₀ (le_max_left 0 (|a| - r)) (abs_nonneg v)).mpr hl
  · simpa only [sq_abs] using
      (sq_le_sq₀ (abs_nonneg v) ((abs_nonneg v).trans hh)).mpr hh

/-- S3. The disk supplies a second upper bound on the sum of squares. -/
theorem geometryFacts : GeometryFacts := by
  intro C w r h
  obtain ⟨hu, hr, hi⟩ := h
  obtain ⟨re, rl, ru⟩ := coordinateBounds ((Complex.abs_re_le_norm w).trans hu) hr
  obtain ⟨im, il, iu⟩ := coordinateBounds ((Complex.abs_im_le_norm w).trans hu) hi
  have hn : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, pow_two, pow_two]
  refine ⟨re, im, ?_, le_min ?_ ?_⟩
  · rw [hn]; exact add_le_add rl il
  · simpa only [one_pow] using (sq_le_sq₀ (norm_nonneg w) zero_le_one).mpr hu
  · rw [hn]; exact add_le_add ru iu

end OscInt.SparseSeriesAux
