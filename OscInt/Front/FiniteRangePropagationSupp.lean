/-
Copyright (c) 2026 Thomas Falk III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Falk III
SPDX-License-Identifier: Apache-2.0
-/
import Blueprint.FiniteRangePropagation

/-! # Batch PRP, part P-supp: supports of the iterates of the unit datum (route `docs/proof-PRP.md`) -/

namespace OscInt.FiniteRangePropagationAux.P1

open OscInt.Statements OscInt.Blueprint.FiniteRangePropagation

/-- One hop: if `x ∉ R_{k+1}` and `z ∈ S`, then `x − z ∉ R_k`. -/
theorem supp_sub_not_mem (d : ℕ) (S : Finset (Fin d → ℤ)) (y : Fin d → ℤ) (k : ℕ) (x z : Fin d → ℤ)
    (hz : z ∈ S) (hx : x ∉ hopReach d S y (k + 1)) : x - z ∉ hopReach d S y k := by
  intro hxz
  apply hx
  show x ∈ hopReach d S y k ∪ Finset.image₂ (· + ·) (hopReach d S y k) S
  refine Finset.mem_union_right _ (Finset.mem_image₂.mpr ⟨x - z, hxz, z, hz, ?_⟩)
  simp

/-- The iterates of the unit datum vanish outside the reachable sets. -/
theorem supp_iterate_zero (d : ℕ) (S : Finset (Fin d → ℤ)) (h : (Fin d → ℤ) → ℂ) (y : Fin d → ℤ) :
    ∀ (k : ℕ) (x : Fin d → ℤ), x ∉ hopReach d S y k → (hopApply d S h)^[k] (siteDelta d y) x = 0 := by
  intro k
  induction k with
  | zero =>
    intro x hx
    have hxy : x ≠ y := fun e => hx (by rw [e]; exact Finset.mem_singleton_self y)
    simp [siteDelta, hxy]
  | succ k ih =>
    intro x hx
    rw [Function.iterate_succ_apply']
    refine Finset.sum_eq_zero fun z hz => ?_
    rw [ih (x - z) (supp_sub_not_mem d S y k x z hz hx), mul_zero]

/-- The reachable sets increase with the number of hops. -/
theorem supp_reach_mono (d : ℕ) (S : Finset (Fin d → ℤ)) (y : Fin d → ℤ) :
    Monotone (hopReach d S y) :=
  monotone_nat_of_le_succ fun _ => Finset.subset_union_left

/-- **P-supp** The iterates of the unit datum vanish outside the reachable sets, which increase with `k` and contain
`y`. -/
theorem suppFacts : SuppFacts := by
  intro d S h y
  refine ⟨supp_iterate_zero d S h y, fun k N hkN => supp_reach_mono d S y hkN, fun N => ?_⟩
  exact supp_reach_mono d S y (Nat.zero_le N) (Finset.mem_singleton_self y)

end OscInt.FiniteRangePropagationAux.P1
