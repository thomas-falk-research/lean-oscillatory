/-
Copyright (c) 2026 Thomas Falk III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Falk III
SPDX-License-Identifier: Apache-2.0
-/
import Blueprint.FiniteRange

/-! # Batch FRG: the lead's assembly of the four statements from the blueprint parts (route `docs/proof-FRG.md`) -/

namespace OscInt.FiniteRangeAux

open OscInt.Statements OscInt.Blueprint.FiniteRange

theorem frgE_of (hOp : OpFacts) (hExp : ExpSolutionFacts) (hU : UniqueFacts) :
    FiniteRangeExistsUniqueStatement := by
  intro d S h f
  obtain ⟨A, hA, _⟩ := hOp d S h
  exact ⟨_, hExp d S h A hA f, fun v hv => hU d S h f v _ hv (hExp d S h A hA f)⟩

theorem frgN_of (hOp : OpFacts) (hSym : SymmFacts) (hN : NormFacts) : FiniteRangeNormStatement := by
  intro d S h hH f u hu t
  obtain ⟨A, hA, _⟩ := hOp d S h
  exact hN d S h A hA (hSym d S h hH A hA) f u hu t

/-- The coordinate at `x` of the vector Taylor sum is the coordinate Taylor sum of the statement. -/
theorem taylor_coord (d : ℕ) (S : Finset (Fin d → ℤ)) (h : (Fin d → ℤ) → ℂ) (A : LatticeL2 d →L[ℂ] LatticeL2 d)
    (hPow : PowFacts) (hA : IsHopOp d S h A) (f : LatticeL2 d) (t : ℝ) (N : ℕ) (x : Fin d → ℤ) :
    (∑ k ∈ Finset.range (N + 1), ((Complex.I * t) ^ k / (k.factorial : ℂ)) • (A ^ k) f : LatticeL2 d) x =
      ∑ k ∈ Finset.range (N + 1),
        (Complex.I * t) ^ k / (k.factorial : ℂ) * (hopApply d S h)^[k] (fun y => f y) x := by
  rw [lp.coeFn_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, hPow d S h A hA k f x]

theorem frgT_of (hOp : OpFacts) (hSym : SymmFacts) (hN : NormFacts) (hPow : PowFacts) (hT : TaylorFacts) :
    FiniteRangeTaylorStatement := by
  intro d S h hH f u hu t N x
  obtain ⟨A, hA, hM⟩ := hOp d S h
  have hcons : ∀ (f : LatticeL2 d) (u : ℝ → LatticeL2 d), IsFiniteRangeSolution d S h f u → ∀ t : ℝ, ‖u t‖ = ‖f‖ :=
    fun f u hu t => hN d S h A hA (hSym d S h hH A hA) f u hu t
  have key := hT d S h A hA hM hcons f u hu t N
  refine le_trans ?_ key
  rw [← taylor_coord d S h A hPow hA f t N x]
  have hsub := lp.norm_apply_le_norm (p := 2) (by norm_num)
    (u t - ∑ k ∈ Finset.range (N + 1), ((Complex.I * t) ^ k / (k.factorial : ℂ)) • (A ^ k) f) x
  rwa [lp.coeFn_sub, Pi.sub_apply] at hsub

theorem frgK_of (hOp : OpFacts) (hExp : ExpSolutionFacts) (hU : UniqueFacts) (hConv : KernelConvFacts) :
    FiniteRangeKernelStatement := by
  intro d S h hH f u hu t x
  obtain ⟨A, hA, _⟩ := hOp d S h
  have heq := hU d S h f u _ hu (hExp d S h A hA f)
  rw [heq]
  exact hConv d S h hH A hA f t x

end OscInt.FiniteRangeAux
