/-
Copyright (c) 2026 Thomas Falk III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Falk III
SPDX-License-Identifier: Apache-2.0
-/
import Blueprint.FiniteRangePropagation
import OscInt.Front.FiniteRangeFinal

/-! # Batch PRP: the lead's assembly of the five statements from the blueprint parts (route `docs/proof-PRP.md`) -/

namespace OscInt.FiniteRangePropagationAux

open OscInt.Statements OscInt.Blueprint.FiniteRangePropagation

theorem propP_of (hE : EncFacts) : FiniteRangeEnclosureStatement := hE

theorem propR_of (hR : RecFacts) : FiniteRangeRecurrenceStatement := hR

/-- The Taylor polynomial of the unit datum vanishes outside the reachable set. -/
theorem taylor_zero_of (hS : SuppFacts) (d : ℕ) (S : Finset (Fin d → ℤ)) (h : (Fin d → ℤ) → ℂ)
    (y : Fin d → ℤ) (t : ℝ) (N : ℕ) (x : Fin d → ℤ) (hx : x ∉ hopReach d S y N) :
    hopTaylor d S h (siteDelta d y) t N x = 0 := by
  unfold hopTaylor
  refine Finset.sum_eq_zero fun k hk => ?_
  have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [(hS d S h y).1 k x (fun hxk => hx ((hS d S h y).2.1 k N hkN hxk)), mul_zero]

theorem propS_of (hD : DeltaFacts) (hS : SuppFacts) (hE : EncFacts) : FiniteRangeSupportStatement := by
  intro d S h hH y u hu t N
  refine ⟨fun x hx => taylor_zero_of hS d S h y t N x hx, fun m hm x => ?_⟩
  obtain ⟨hcoord, hnorm⟩ := hD d y
  have enc := (hE d S h hH _ u hu t N x).2.2.2.1
  rw [hcoord, hnorm, mul_one] at enc
  have hm0 : 0 ≤ m := le_trans (norm_nonneg _) (hm y ((hS d S h y).2.2 N))
  refine le_trans enc (min_le_min_left _ (add_le_add_left ?_ _))
  by_cases hx : x ∈ hopReach d S y N
  · exact hm x hx
  · rw [taylor_zero_of hS d S h y t N x hx, norm_zero]; exact hm0

theorem propU_of (hL : LipFacts) (hDu : DuhamelFacts) : FiniteRangePerturbationStatement := by
  intro d S h g hh hg f u v hu hv t s
  have nu := OscInt.API.finiteRangeNorm d S h hh f u hu
  have nv := OscInt.API.finiteRangeNorm d S g hg f v hv
  refine ⟨?_, ?_, ?_⟩
  · calc ‖u t - v s‖ ≤ ‖u t‖ + ‖v s‖ := norm_sub_le _ _
      _ = 2 * ‖f‖ := by rw [nu t, nv s]; ring
  · calc ‖u t - v s‖ ≤ ‖u t - u s‖ + ‖u s - v s‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ |t - s| * hopMass d S h * ‖f‖ + |s| * hopMass d S (h - g) * ‖f‖ :=
          add_le_add (hL d S h hh f u hu t s) (hDu d S h g hh hg f u v hu hv s)
      _ = (|t - s| * hopMass d S h + |s| * hopMass d S (h - g)) * ‖f‖ := by ring
  · calc ‖u t - v s‖ ≤ ‖u t - v t‖ + ‖v t - v s‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ |t| * hopMass d S (h - g) * ‖f‖ + |t - s| * hopMass d S g * ‖f‖ :=
          add_le_add (hDu d S h g hh hg f u v hu hv t) (hL d S g hg f v hv t s)
      _ = (|t - s| * hopMass d S g + |t| * hopMass d S (h - g)) * ‖f‖ := by ring

theorem hopE_of (hD : DeltaFacts) (hR : RecFacts) (hE : EncFacts) (hM : MassFacts) : HopEntryStatement := by
  intro d S h c D hD0 hc hH a b hb y N x
  refine ⟨OscInt.API.finiteRangeExistsUnique d S h _, fun u hu => ?_⟩
  intro P r w
  obtain ⟨hcoord, hnorm⟩ := hD d y
  have enc := hE d S h hH _ u hu ((a : ℝ) / (b : ℝ)) N x
  rw [hcoord, hnorm, mul_one, hR d S h c D hD0 hc a b hb y N x] at enc
  obtain ⟨e1, e2, e3, e4, -, -⟩ := enc
  have hM0 : 0 ≤ hopMass d S h := Finset.sum_nonneg fun z _ => norm_nonneg (h z)
  have hrr : hopRadius (hopMass d S h) ((a : ℝ) / (b : ℝ)) N ≤ r :=
    hM.2 _ _ _ N hM0 (hM.1 d S h c D hD0 hc)
  have w0 : 0 ≤ ‖w‖ := norm_nonneg w
  have up : ‖w‖ ≤ min 1 (‖P‖ + r) := le_trans e4 (min_le_min_left _ (add_le_add_right hrr _))
  have lo : ‖P‖ - r ≤ ‖w‖ := le_trans (sub_le_sub_left hrr _) e3
  refine ⟨le_trans e1 hrr, le_trans e2 hrr, lo, up, ?_, ?_⟩
  · exact pow_le_pow_left₀ (le_max_left _ _) (max_le w0 lo) 2
  · exact pow_le_pow_left₀ w0 up 2

end OscInt.FiniteRangePropagationAux
