/-
Copyright (c) 2026 Thomas Falk III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Falk III
SPDX-License-Identifier: Apache-2.0
-/
import Blueprint.SparseSeries
import OscInt.Front.FiniteRangePropagationFinal

/-! # Assembly of the four claims from the SPARSE interfaces and HOP-E -/

namespace OscInt.SparseSeriesAux

open OscInt.Statements OscInt.Blueprint.SparseSeries

/-- The window is a finitely supported function. Subtracting it gives the zero prefix for S1. -/
theorem sparseTail_of (ext : ExteriorFacts) (prod : ProductFacts) : SparseTailStatement := by
  intro m N g x S f A B hw he
  obtain ⟨hg, inside, rows, acc⟩ := hw
  let t : ℤ → ℂ := fun k => if k ∈ S then ∏ j, A k j else 0
  let v := fun k => f k - t k
  have off : ∀ k ∉ S, t k = 0 := fun k hk => ite_eq_right hk
  have hz : ∀ k : ℤ, k.natAbs ≤ N → v k = 0 := by
    intro k hk
    exact sub_eq_zero.mpr (rows k hk)
  have hv : SparseExterior N x v := by
    refine ⟨he.1, he.2.1, ?_⟩
    intro k hk
    have ho : k ∉ S := fun h => (not_le.mpr hk) (inside k h)
    simpa only [v, off k ho, sub_zero] using he.2.2 k hk
  obtain ⟨sv, tv⟩ := ext N x v hv hz
  have st : HasSum t (∑ k ∈ S, t k) := hasSum_sum_of_ne_finset_zero off
  have hf : f = fun k => v k + t k := by funext k; exact (sub_add_cancel _ _).symm
  have bound : ‖(∑ k ∈ S, t k) - ∑ k ∈ S, ∏ j, B k j‖ ≤
      (S.card : ℝ) * ((1 + 3 / g) ^ m - 1) := by
    rw [← Finset.sum_sub_distrib]
    have hb : ∀ k ∈ S, ‖t k - ∏ j, B k j‖ ≤ (1 + 3 / g) ^ m - 1 := by
      intro k hk
      simpa only [t, ite_eq_left hk] using prod m (3/g) (A k) (B k) (by positivity) (acc k hk)
    simpa only [Finset.sum_const, nsmul_eq_mul] using norm_sum_le_of_le S hb
  rw [hf]
  refine ⟨sv.add st.summable, ?_⟩
  rw [sv.tsum_add st.summable, st.tsum_eq, add_sub_assoc]
  exact (norm_add_le _ _).trans (add_le_add tv bound)

/-- S3 gives the real endpoints needed by each of the three uses of S4. -/
theorem sparseRead_of (geo : GeometryFacts) (dec : DecodeFacts) : SparseReadStatement := by
  intro p R I P C r fits w hw
  obtain ⟨_, _, _, _, _, re, im, prob⟩ := fits
  obtain ⟨a, b, c⟩ := geo C w r hw
  exact ⟨dec _ _ _ _ _ re a, dec _ _ _ _ _ im b, dec _ _ _ _ _ prob c⟩

/-- Compatibility with the superseded BOX statement by first projections. -/
theorem sparseBox_of (read : SparseReadStatement) : SparseBoxStatement := by
  intro p R I P C r fits w hw hr hi
  obtain ⟨a, b, c⟩ := read p R I P C r fits w ⟨hw, hr, hi⟩
  exact ⟨a.1, b.1, c.1⟩

/-- The HOP-E upper bound on the modulus supplies the unit disk assumption. -/
theorem sparseEntry_of (box : SparseBoxStatement) : SparseEntryStatement := by
  intro d S h c D hd hc her a b hb y x N p R I P fits
  obtain ⟨unique, enc⟩ := OscInt.API.hopEntry d S h c D hd hc her a b hb y N x
  refine ⟨unique, ?_⟩
  intro u hu
  obtain ⟨hr, hi, _, hn, _, _⟩ := enc u hu
  exact box p R I P _ _ fits _ (hn.trans (min_le_left _ _)) hr hi

end OscInt.SparseSeriesAux
