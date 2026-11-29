/-
Copyright (c) 2026 Thomas Falk III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Falk III
SPDX-License-Identifier: Apache-2.0
-/
import Blueprint.FiniteRange
import OscInt.Front.LatticeGroupStencil

/-!
# Batch FRG, part F-conv (1/4): the stencils of a finite-range hopping operator

Route `docs/proof-FRG.md`, row F-conv; interfaces `Blueprint/FiniteRange.lean`. The stencil `c_k = H^k δ₀` (the
`k`-fold `hopApply` of the Kronecker mass at `0`) is in `ℓ¹` with `Σ_z |c_k(z)| ≤ M^k`, and `A^k` acts on `ℓ²` as
convolution with `c_k`, for any operator `A` with the coordinate formula. Generalises `LatticeGroupStencil.lean`.
-/

namespace OscInt.FiniteRangeAux.Conv

open OscInt.Statements OscInt.Blueprint.FiniteRange

/-- The stencil `c_k = H^k δ₀`, the `k`-fold coordinate formula applied to the Kronecker mass at `0`. -/
noncomputable def hopStencil (d : ℕ) (S : Finset (Fin d → ℤ)) (h : (Fin d → ℤ) → ℂ) (k : ℕ) :
    (Fin d → ℤ) → ℂ :=
  (hopApply d S h)^[k] (fun z => if z = 0 then 1 else 0)

variable {d : ℕ} {S : Finset (Fin d → ℤ)} {h : (Fin d → ℤ) → ℂ}

theorem hopStencil_succ (k : ℕ) : hopStencil d S h (k + 1) = hopApply d S h (hopStencil d S h k) :=
  Function.iterate_succ_apply' _ _ _

theorem hop_norm_le (g : (Fin d → ℤ) → ℂ) (x : Fin d → ℤ) :
    ‖hopApply d S h g x‖ ≤ ∑ z ∈ S, ‖h z‖ * ‖g (x - z)‖ := by
  unfold hopApply
  refine (norm_sum_le _ _).trans (le_of_eq ?_)
  simp only [norm_mul]

theorem hop_shift_summable {g : (Fin d → ℤ) → ℂ} (hg : Summable fun z => ‖g z‖) (z : Fin d → ℤ) :
    Summable fun x => ‖g (x - z)‖ :=
  (Equiv.subRight z).summable_iff.mpr hg

theorem hop_majorant_summable {g : (Fin d → ℤ) → ℂ} (hg : Summable fun z => ‖g z‖) :
    Summable fun x => ∑ z ∈ S, ‖h z‖ * ‖g (x - z)‖ :=
  summable_sum fun z _ => (hop_shift_summable hg z).mul_left _

theorem hop_majorant_tsum {g : (Fin d → ℤ) → ℂ} (hg : Summable fun z => ‖g z‖) :
    ∑' x, ∑ z ∈ S, ‖h z‖ * ‖g (x - z)‖ = hopMass d S h * ∑' x, ‖g x‖ := by
  rw [Summable.tsum_finsetSum (fun z _ => (hop_shift_summable hg z).mul_left _)]
  unfold hopMass
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [tsum_mul_left]
  congr 1
  exact (Equiv.subRight z).tsum_eq (fun x => ‖g x‖)

theorem hop_l1 {g : (Fin d → ℤ) → ℂ} (hg : Summable fun z => ‖g z‖) :
    Summable (fun x => ‖hopApply d S h g x‖) ∧
      ∑' x, ‖hopApply d S h g x‖ ≤ hopMass d S h * ∑' x, ‖g x‖ := by
  have hm := hop_majorant_summable (S := S) (h := h) hg
  have hs := Summable.of_nonneg_of_le (fun x => norm_nonneg _) (hop_norm_le g) hm
  exact ⟨hs, (hs.tsum_le_tsum (hop_norm_le g) hm).trans_eq (hop_majorant_tsum hg)⟩

theorem hopMass_nonneg : 0 ≤ hopMass d S h :=
  Finset.sum_nonneg fun z _ => norm_nonneg (h z)

theorem hopStencil_l1 (k : ℕ) :
    Summable (fun z => ‖hopStencil d S h k z‖) ∧ ∑' z, ‖hopStencil d S h k z‖ ≤ hopMass d S h ^ k := by
  classical
  induction k with
  | zero =>
      simp only [hopStencil, Function.iterate_zero, id, apply_ite norm, norm_one, norm_zero]
      exact ⟨(hasSum_ite_eq 0 1).summable, by rw [tsum_ite_eq]; simp⟩
  | succ k ih =>
      obtain ⟨hs, hb⟩ := hop_l1 (S := S) (h := h) ih.1
      rw [hopStencil_succ]
      refine ⟨hs, hb.trans ?_⟩
      rw [pow_succ']
      exact mul_le_mul_of_nonneg_left ih.2 hopMass_nonneg

theorem hopStencil_succ_mul (k : ℕ) (f : (Fin d → ℤ) → ℂ) (x y : Fin d → ℤ) :
    hopStencil d S h (k + 1) (x - y) * f y = ∑ z ∈ S, h z * (hopStencil d S h k (x - z - y) * f y) := by
  rw [hopStencil_succ, hopApply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [sub_right_comm, mul_assoc]

theorem hopStencil_conv (A : LatticeL2 d →L[ℂ] LatticeL2 d) (hA : IsHopOp d S h A) (k : ℕ) :
    ∀ (f : LatticeL2 d) (x : Fin d → ℤ), (A ^ k) f x = ∑' y, hopStencil d S h k (x - y) * f y := by
  classical
  induction k with
  | zero =>
      intro f x
      simp [hopStencil, sub_eq_zero]
  | succ k ih =>
      intro f x
      have hs (x' : Fin d → ℤ) :=
        (OscInt.LatticeStencilAux.convolution_norm_summable (hopStencil_l1 (S := S) (h := h) k).1 f x').of_norm
      rw [pow_succ', mul_apply_eq_comp, hA, hopApply]
      simp_rw [ih, hopStencil_succ_mul]
      rw [Summable.tsum_finsetSum (fun z _ => (hs (x - z)).mul_left (h z))]
      exact Finset.sum_congr rfl fun z _ => (tsum_mul_left).symm

end OscInt.FiniteRangeAux.Conv
