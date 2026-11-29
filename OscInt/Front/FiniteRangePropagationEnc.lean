/-
Copyright (c) 2026 Thomas Falk III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Falk III
SPDX-License-Identifier: Apache-2.0
-/
import Blueprint.FiniteRangePropagation
import OscInt.Front.FiniteRangeFinal

/-!
# Batch PRP, part P-enc: the enclosures of PROP-P (route `docs/proof-PRP.md`)

From the disk bound `‖u(t, x) − p_N(x)‖ ≤ r_N ‖f‖` of FRG-T (`OscInt.API.finiteRangeTaylor`) and the cap
`|u(t, x)| ≤ ‖u(t)‖ = ‖f‖` of FRG-N (`OscInt.API.finiteRangeNorm`): the parts by `|Re z|, |Im z| ≤ |z|`, the modulus
by the reverse triangle inequality both ways, the squares by monotonicity of squaring on `[0, ∞)`.
-/

namespace OscInt.FiniteRangePropagationAux.P2

open OscInt.Statements OscInt.Blueprint.FiniteRangePropagation

/-- Pointwise enclosures from a disk bound `‖w − p‖ ≤ r` and a cap `‖w‖ ≤ F`. -/
theorem enc_of_disk (w p : ℂ) (r F : ℝ) (hd : ‖w - p‖ ≤ r) (hF : ‖w‖ ≤ F) :
    |w.re - p.re| ≤ r ∧ |w.im - p.im| ≤ r ∧ ‖p‖ - r ≤ ‖w‖ ∧ ‖w‖ ≤ min F (‖p‖ + r) ∧
      (max 0 (‖p‖ - r)) ^ 2 ≤ ‖w‖ ^ 2 ∧ ‖w‖ ^ 2 ≤ (min F (‖p‖ + r)) ^ 2 := by
  have hre : |w.re - p.re| ≤ r := by
    rw [← Complex.sub_re]; exact (Complex.abs_re_le_norm _).trans hd
  have him : |w.im - p.im| ≤ r := by
    rw [← Complex.sub_im]; exact (Complex.abs_im_le_norm _).trans hd
  have hlo : ‖p‖ - r ≤ ‖w‖ := by
    have h1 := norm_sub_norm_le p w
    rw [norm_sub_rev] at h1
    linarith
  have hup : ‖w‖ ≤ min F (‖p‖ + r) := by
    refine le_min hF ?_
    have h1 := norm_sub_norm_le w p
    linarith
  refine ⟨hre, him, hlo, hup, ?_, ?_⟩
  · exact pow_le_pow_left₀ (le_max_left _ _) (max_le (norm_nonneg _) hlo) 2
  · exact pow_le_pow_left₀ (norm_nonneg _) hup 2

/-- **P-enc** PROP-P, from FRG-T and FRG-N. -/
theorem encFacts : EncFacts := by
  intro d S h hH f u hu t N x
  have hd := OscInt.API.finiteRangeTaylor d S h hH f u hu t N x
  have hF : ‖u t x‖ ≤ ‖f‖ := by
    rw [← OscInt.API.finiteRangeNorm d S h hH f u hu t]
    exact lp.norm_apply_le_norm (by norm_num) (u t) x
  exact enc_of_disk (u t x) (hopTaylor d S h (fun y => f y) t N x) _ _ hd hF

end OscInt.FiniteRangePropagationAux.P2
