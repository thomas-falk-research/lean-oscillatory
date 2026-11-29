/-
Copyright (c) 2026 Thomas Falk III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Falk III
SPDX-License-Identifier: Apache-2.0
-/
import OscInt.Front.FiniteRangePropagationLip

/-!
# Batch PRP, part P-duh: the Duhamel bound for two hoppings

Route `docs/proof-PRP.md` (row P-duh); interfaces `Blueprint/FiniteRangePropagation.lean`. Proves `DuhamelFacts`:
with `X = I • A`, `Y = I • B` (FRG's operators of `h` and `g`, restricted to `ℝ`), the curve
`φ(σ) = exp((s − σ) • X) (v σ)` has derivative `exp((s − σ) • X) ((Y − X) (v σ))` (`hasDerivAt_exp_smul_const`,
`HasDerivAt.scomp`, `HasDerivAt.clm_apply`), of norm at most `M_{g−h} ‖f‖` (`exp(τ • X)` keeps norms by FRG-N, since
`τ ↦ exp(τ • X) w` is a solution; `B − A` is the hop operator of `g − h`); the end points are `φ(s) = v s` and
`φ(0) = u s` (FRG-E uniqueness), and the mean-value inequality concludes.
-/

noncomputable section

namespace OscInt.FiniteRangePropagationAux.P3

open OscInt.Statements OscInt.Blueprint.FiniteRangePropagation OscInt.FiniteRangeAux

/-- FRG's vector field `I • A` as a real-linear operator. -/
def iHopR (d : ℕ) (S : Finset (Fin d → ℤ)) (h : (Fin d → ℤ) → ℂ) : LatticeL2 d →L[ℝ] LatticeL2 d :=
  (Complex.I • frgHopOperator d S h).restrictScalars ℝ

/-- `exp(0 • X) = 1`; `zero_smul` does not fire on the operator space, so pointwise. -/
theorem expR_zero (d : ℕ) (S : Finset (Fin d → ℤ)) (h : (Fin d → ℤ) → ℂ) :
    NormedSpace.exp ((0 : ℝ) • iHopR d S h) = 1 := by
  have h0 : (0 : ℝ) • iHopR d S h = 0 := by
    ext g x
    simp
  rw [h0, NormedSpace.exp_zero]

/-- `τ ↦ exp(τ • X) w` is a solution with datum `w`. -/
theorem expR_solution (d : ℕ) (S : Finset (Fin d → ℤ)) (h : (Fin d → ℤ) → ℂ) (w : LatticeL2 d) :
    IsFiniteRangeSolution d S h w (fun τ => NormedSpace.exp (τ • iHopR d S h) w) := by
  refine ⟨?_, fun τ => ⟨iHopR d S h (NormedSpace.exp (τ • iHopR d S h) w), ?_, fun x => ?_⟩⟩
  · beta_reduce
    rw [expR_zero]
    rfl
  · exact ((ContinuousLinearMap.apply ℝ (LatticeL2 d) w).hasFDerivAt).comp_hasDerivAt τ
      (hasDerivAt_exp_smul_const' (iHopR d S h) τ)
  · change Complex.I * (frgHopOperator d S h (NormedSpace.exp (τ • iHopR d S h) w)) x = _
    rw [frgHopOperator_isHopOp]

/-- For Hermitian `h`, `exp(τ • X)` keeps norms (FRG-N). -/
theorem expR_norm (d : ℕ) (S : Finset (Fin d → ℤ)) (h : (Fin d → ℤ) → ℂ) (hH : IsHermitianHopping d S h)
    (τ : ℝ) (w : LatticeL2 d) : ‖NormedSpace.exp (τ • iHopR d S h) w‖ = ‖w‖ :=
  OscInt.API.finiteRangeNorm d S h hH w _ (expR_solution d S h w) τ

/-- `B − A` is the hop operator of `g − h`, so `‖(Y − X) w‖ ≤ M_{h−g} ‖w‖`. -/
theorem iHopR_sub_norm_le (d : ℕ) (S : Finset (Fin d → ℤ)) (h g : (Fin d → ℤ) → ℂ) (w : LatticeL2 d) :
    ‖(iHopR d S g - iHopR d S h) w‖ ≤ hopMass d S (h - g) * ‖w‖ := by
  have hBA : frgHopOperator d S g w - frgHopOperator d S h w = frgHopOperator d S (g - h) w := by
    apply lp.ext
    funext x
    change frgHopOperator d S g w x - frgHopOperator d S h w x = frgHopOperator d S (g - h) w x
    rw [frgHopOperator_isHopOp d S g, frgHopOperator_isHopOp d S h, frgHopOperator_isHopOp d S (g - h)]
    simp only [hopApply, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
  have hM : hopMass d S (g - h) = hopMass d S (h - g) :=
    Finset.sum_congr rfl fun z _ => norm_sub_rev (g z) (h z)
  change ‖Complex.I • frgHopOperator d S g w - Complex.I • frgHopOperator d S h w‖ ≤ _
  rw [← smul_sub, norm_smul, Complex.norm_I, one_mul, hBA, ← hM]
  exact (frgHopOperator d S (g - h)).le_of_opNorm_le (frgHopOperator_norm_le d S (g - h)) w

/-- The derivative of the Duhamel curve `σ ↦ exp((s − σ) • X) (v σ)`. -/
theorem duhamel_hasDerivAt (d : ℕ) (S : Finset (Fin d → ℤ)) (h g : (Fin d → ℤ) → ℂ) (f : LatticeL2 d)
    (v : ℝ → LatticeL2 d) (hv : IsFiniteRangeSolution d S g f v) (s σ : ℝ) :
    HasDerivAt (fun r => NormedSpace.exp ((s - r) • iHopR d S h) (v r))
      (NormedSpace.exp ((s - σ) • iHopR d S h) ((iHopR d S g - iHopR d S h) (v σ))) σ := by
  have he : HasDerivAt (fun r => NormedSpace.exp ((s - r) • iHopR d S h))
      ((-1 : ℝ) • (NormedSpace.exp ((s - σ) • iHopR d S h) * iHopR d S h)) σ :=
    (hasDerivAt_exp_smul_const (iHopR d S h) (s - σ)).scomp σ ((hasDerivAt_id σ).const_sub s)
  have hvd : HasDerivAt v (iHopR d S g (v σ)) σ :=
    solution_hasDerivAt d S g _ (frgHopOperator_isHopOp d S g) f v hv σ
  convert he.clm_apply hvd using 1
  change _ = (-1 : ℝ) • NormedSpace.exp ((s - σ) • iHopR d S h) (iHopR d S h (v σ)) +
    NormedSpace.exp ((s - σ) • iHopR d S h) (iHopR d S g (v σ))
  rw [neg_one_smul, ← sub_eq_neg_add, ← map_sub]
  rfl

/-- **P-duh**, the exact blueprint type. -/
theorem duhamelFacts : DuhamelFacts := by
  intro d S h g hh hg f u v hu hv s
  have hb : ∀ σ ∈ (Set.univ : Set ℝ),
      ‖NormedSpace.exp ((s - σ) • iHopR d S h) ((iHopR d S g - iHopR d S h) (v σ))‖ ≤
        hopMass d S (h - g) * ‖f‖ := fun σ _ => by
    rw [expR_norm d S h hh, ← OscInt.API.finiteRangeNorm d S g hg f v hv σ]
    exact iHopR_sub_norm_le d S h g (v σ)
  have key := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun σ _ => (duhamel_hasDerivAt d S h g f v hv s σ).hasDerivWithinAt) hb convex_univ (Set.mem_univ 0)
    (Set.mem_univ s)
  have hus : u s = NormedSpace.exp ((s - 0) • iHopR d S h) (v 0) := by
    rw [sub_zero, hv.1]
    exact congrFun ((OscInt.API.finiteRangeExistsUnique d S h f).unique hu (expR_solution d S h f)) s
  have hvs : NormedSpace.exp ((s - s) • iHopR d S h) (v s) = v s := by
    rw [sub_self, expR_zero]
    rfl
  rw [hvs, ← hus, norm_sub_rev, Real.norm_eq_abs, sub_zero] at key
  linarith [key]

end OscInt.FiniteRangePropagationAux.P3
