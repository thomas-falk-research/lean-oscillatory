/-
Copyright (c) 2026 Thomas Falk III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Falk III
SPDX-License-Identifier: Apache-2.0
-/
import Blueprint.SplitTaylor
import OscInt.Front.FiniteRangeOp
import OscInt.Front.FiniteRangePropagationWalk

/-! # Batch SPLIT: the lead's assembly of the three statements from the blueprint parts (route `docs/proof-SPLIT.md`) -/

namespace OscInt.SplitTaylorAux

open OscInt.Statements OscInt.Blueprint.SplitTaylor

theorem splitWalk_of (hW : WalkPairFacts) : SplitWalkStatement := hW

/-- SPLIT-G from SPLIT-T: with `D = 1` and `h = c` (as complex numbers), P-walk turns the Gaussian walks into the
iterates of the unit datum, and `GaussianInt.toComplex` is an injective ring homomorphism that commutes with `star`. -/
theorem splitGaussWalk_of (hW : WalkPairFacts) : SplitGaussWalkStatement := by
  intro d S c hc x y p q
  set h : (Fin d → ℤ) → ℂ := fun z => GaussianInt.toComplex (c z) with hh
  have hH : IsHermitianHopping d S h := fun z hz =>
    ⟨(hc z hz).1, by simp only [hh, (hc z hz).2, GaussianInt.toComplex_star]⟩
  have hcD : ∀ z ∈ S, h z = GaussianInt.toComplex (c z) / ((1 : ℕ) : ℂ) := fun z _ => by simp [hh]
  have walk : ∀ (w : Fin d → ℤ) (k : ℕ) (s : Fin d → ℤ),
      GaussianInt.toComplex (gaussWalk d S c w k s) = (hopApply d S h)^[k] (siteDelta d w) s := fun w k s => by
    rw [OscInt.FiniteRangePropagationAux.P1.walkFacts d S h c 1 Nat.one_pos hcD w k s]; simp
  apply GaussianInt.toComplex_inj.mp
  rw [walk, hW d S h hH x y p q, map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [map_mul, GaussianInt.toComplex_star, walk, walk]

/-- RES-M from S3 (given S2) and S4, with the operator of F-op. -/
theorem splitMoment_of (hT : MomentTaylorFacts) (hP : MomentPairFacts) (hN : NormSumFacts) :
    SplitMomentStatement := by
  intro d S h hH y u hu t N M x
  obtain ⟨A, hA, -⟩ := OscInt.FiniteRangeAux.opFacts d S h
  have key := hP hT d S h hH A hA y u hu t N M x
  rwa [hN d S h A hA y (N + 1), hN d S h A hA x (M + 1)] at key

end OscInt.SplitTaylorAux
