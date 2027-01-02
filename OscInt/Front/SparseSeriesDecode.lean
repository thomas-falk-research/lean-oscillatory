/-
Copyright (c) 2026 Thomas Falk III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Falk III
SPDX-License-Identifier: Apache-2.0
-/
import Blueprint.SparseSeries

namespace OscInt.SparseSeriesAux

open OscInt.Statements OscInt.Blueprint.SparseSeries

/-- S4. Keep the endpoints rational throughout. In particular the midpoint does not use
integer division, even if the two endpoints have opposite parity. -/
theorem decodeFacts : DecodeFacts := by
  intro p q lo hi v hc hv
  obtain ⟨⟨_, width⟩, left, right⟩ := hc
  have hl := left.trans hv.1
  have hr := hv.2.trans right
  have hs : 0 < (sparseScale p : ℝ) := by unfold sparseScale; positivity
  have scale : (sparseScale p : ℝ) = 10 ^ p * 10000 := by
    unfold sparseScale
    rw [Nat.cast_pow, pow_add]
    norm_num
  have hw : (q.2 : ℝ) - (q.1 : ℝ) ≤ 10000 := by exact_mod_cast width
  have full : (q.2 : ℝ) / sparseScale p - (q.1 : ℝ) / sparseScale p ≤ 1 / (10 : ℝ) ^ p := by
    rw [div_sub_div_same, scale, div_le_div_iff₀ (by positivity) (by positivity)]
    simpa only [one_mul, mul_comm (10000 : ℝ)] using
      mul_le_mul_of_nonneg_right hw (show 0 ≤ (10 : ℝ) ^ p by positivity)
  have half : ((q.2 : ℝ) - (q.1 : ℝ)) / (2 * sparseScale p) =
      ((q.2 : ℝ) / sparseScale p - (q.1 : ℝ) / sparseScale p) / 2 := by
    rw [div_sub_div_same, div_div, mul_comm (2 : ℝ)]
  have mid : ((q.1 : ℝ) + (q.2 : ℝ)) / (2 * sparseScale p) =
      ((q.1 : ℝ) / sparseScale p + (q.2 : ℝ) / sparseScale p) / 2 := by
    rw [← add_div, div_div, mul_comm (2 : ℝ)]
  refine ⟨⟨hl, hr, full⟩, ?_, ?_⟩
  · rw [mid, half, abs_le]
    constructor <;> linarith
  · rw [half, mul_comm (2 : ℝ), ← div_div]
    linarith

end OscInt.SparseSeriesAux
