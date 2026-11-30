/-
Copyright (c) 2026 Thomas Falk III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Falk III
SPDX-License-Identifier: Apache-2.0
-/
import Blueprint.SplitTaylor
import OscInt.Front.FiniteRangeTaylor
import OscInt.Front.FiniteRangeSymm
import OscInt.Front.FiniteRangeNorm
import OscInt.Front.FiniteRangePow
import OscInt.Front.FiniteRangePropagationDelta

/-! # Batch SPLIT, parts S2 and S3: the moment Taylor bound and the pairing bound

Route `docs/proof-SPLIT.md`, parts S2 and S3. Comparison step: `G(0) = 0`, `‖G′(s)‖ ≤ |s|^n/n! C` give
`‖G(t)‖ ≤ |t|^{n+1}/(n+1)! C` (`image_norm_le_of_norm_deriv_right_le_deriv_boundary` on `[0, ∞)`, time reflection
`s ↦ G(−s)` for `t < 0`). S2: induction on `N` over all data at once, with F-taylor's `taySum` and `A ∘ u` a solution
with datum `A f`. S3: induction on `m` over all `g` for `⟪g, R_{N+m}(s)⟫`, using `⟪g, iA r⟫ = i⟪Ag, r⟫` (F-sym) and S2
at `m = 0`; then `g = δ_x`, `m = M + 1`, and coordinates by F-pow and P-delta. No constant is lost.
-/

noncomputable section

namespace OscInt.SplitTaylorAux

open OscInt.Statements OscInt.Blueprint.FiniteRange
open OscInt.FiniteRangeAux.TaylorAux

/-- The boundary `s ↦ s^{n+1}/(n+1)! C` has derivative `s^n/n! C`. -/
theorem s2_boundary_hasDerivAt (n : ℕ) (C x : ℝ) :
    HasDerivAt (fun s : ℝ => s ^ (n + 1) / ((n + 1).factorial : ℝ) * C) (x ^ n / (n.factorial : ℝ) * C) x := by
  have h2 := ((hasDerivAt_pow (n + 1) x).div_const ((n + 1).factorial : ℝ)).mul_const C
  refine h2.congr_deriv ?_
  have hk : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  simp only [Nat.add_sub_cancel, Nat.factorial_succ]
  push_cast
  field_simp

/-- Comparison step on `[0, ∞)`: `G(0) = 0` and `‖G′(s)‖ ≤ s^n/n! C` give `‖G(t)‖ ≤ t^{n+1}/(n+1)! C`. -/
theorem s2_step_nonneg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (n : ℕ) (C : ℝ) (G G' : ℝ → E)
    (hG0 : G 0 = 0) (hG : ∀ s, HasDerivAt G (G' s) s)
    (hb : ∀ s, 0 ≤ s → ‖G' s‖ ≤ s ^ n / (n.factorial : ℝ) * C) (t : ℝ) (ht : 0 ≤ t) :
    ‖G t‖ ≤ t ^ (n + 1) / ((n + 1).factorial : ℝ) * C := by
  refine image_norm_le_of_norm_deriv_right_le_deriv_boundary (f := G) (a := 0) (b := t)
    (fun x _ => (hG x).continuousAt.continuousWithinAt) (fun x _ => (hG x).hasDerivWithinAt) ?_
    (s2_boundary_hasDerivAt n C) (fun x hx => hb x hx.1) ⟨ht, le_refl t⟩
  simp [hG0]

/-- Comparison step on `ℝ`: `G(0) = 0` and `‖G′(s)‖ ≤ |s|^n/n! C` give `‖G(t)‖ ≤ |t|^{n+1}/(n+1)! C`. -/
theorem s2_step {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (n : ℕ) (C : ℝ) (G G' : ℝ → E)
    (hG0 : G 0 = 0) (hG : ∀ s, HasDerivAt G (G' s) s)
    (hb : ∀ s, ‖G' s‖ ≤ |s| ^ n / (n.factorial : ℝ) * C) (t : ℝ) :
    ‖G t‖ ≤ |t| ^ (n + 1) / ((n + 1).factorial : ℝ) * C := by
  rcases le_or_gt 0 t with ht | ht
  · rw [abs_of_nonneg ht]
    exact s2_step_nonneg n C G G' hG0 hG (fun s hs => by simpa [abs_of_nonneg hs] using hb s) t ht
  · have hGn : ∀ s, HasDerivAt (fun s => G (-s)) (-G' (-s)) s := by
      intro s
      have h1 := (hG (-s)).scomp s (hasDerivAt_neg s)
      refine h1.congr_deriv ?_
      simp
    have key := s2_step_nonneg n C (fun s => G (-s)) (fun s => -G' (-s)) (by simpa using hG0) hGn
      (fun s hs => by simpa [abs_of_nonneg hs] using hb (-s)) (-t) (by linarith)
    rw [abs_of_neg ht]
    simpa using key

/-- `A` commutes with the Taylor sum: `A T_n[f](s) = T_n[A f](s)`. -/
theorem s2_apply_taySum (d : ℕ) (A : LatticeL2 d →L[ℂ] LatticeL2 d) (f : LatticeL2 d) (n : ℕ) (s : ℝ) :
    A (taySum d A f n s) = taySum d A (A f) n s := by
  simp only [taySum, map_sum, map_smul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← mul_apply_eq_comp A (A ^ k) f, ← pow_succ', pow_succ, mul_apply_eq_comp]

/-- If `u` is a solution with datum `f`, then `A ∘ u` is a solution with datum `A f`. -/
theorem s2_comp_solution (d : ℕ) (S : Finset (Fin d → ℤ)) (h : (Fin d → ℤ) → ℂ)
    (A : LatticeL2 d →L[ℂ] LatticeL2 d) (hA : IsHopOp d S h A) (f : LatticeL2 d) (u : ℝ → LatticeL2 d)
    (hu : IsFiniteRangeSolution d S h f u) :
    IsFiniteRangeSolution d S h (A f) (fun s => A (u s)) := by
  refine ⟨show A (u 0) = A f by rw [hu.1], fun t => ⟨A ((Complex.I • A) (u t)), ?_, fun x => ?_⟩⟩
  · exact (A.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t (sol_deriv d S h A hA f u hu t)
  · rw [smul_apply, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, hA (A (u t)) x]

/-- The moment bound `‖u(t) − T_n[f](t)‖ ≤ |t|^n/n! ‖Aⁿ f‖` for every solution, by induction on `n` over all data. -/
theorem s2_moment_bound (d : ℕ) (S : Finset (Fin d → ℤ)) (h : (Fin d → ℤ) → ℂ)
    (A : LatticeL2 d →L[ℂ] LatticeL2 d) (hA : IsHopOp d S h A)
    (hnorm : ∀ (f : LatticeL2 d) (u : ℝ → LatticeL2 d), IsFiniteRangeSolution d S h f u → ∀ t : ℝ, ‖u t‖ = ‖f‖)
    (n : ℕ) : ∀ (f : LatticeL2 d) (u : ℝ → LatticeL2 d), IsFiniteRangeSolution d S h f u → ∀ t : ℝ,
      ‖u t - taySum d A f n t‖ ≤ |t| ^ n / (n.factorial : ℝ) * ‖(A ^ n) f‖ := by
  induction n with
  | zero =>
    intro f u hu t
    simp [taySum, hnorm f u hu t]
  | succ n ih =>
    intro f u hu t
    refine s2_step n ‖(A ^ (n + 1)) f‖ (fun s => u s - taySum d A f (n + 1) s)
      (fun s => (Complex.I • A) (u s - taySum d A f n s)) ?_ ?_ ?_ t
    · simp only [taySum_zero, hu.1, sub_self]
    · intro s
      have hs := (sol_deriv d S h A hA f u hu s).sub (taySum_hasDerivAt d A f n s)
      rwa [← map_sub] at hs
    · intro s
      have key := ih (A f) (fun s => A (u s)) (s2_comp_solution d S h A hA f u hu) s
      rw [smul_apply, norm_smul, Complex.norm_I, one_mul, map_sub, s2_apply_taySum, pow_succ A n,
        mul_apply_eq_comp]
      exact key

/-- **S2** The moment form of FRG-T, exact blueprint type. -/
theorem momentTaylorFacts : OscInt.Blueprint.SplitTaylor.MomentTaylorFacts := by
  intro d S h A hA hnorm f u hu t N
  exact s2_moment_bound d S h A hA hnorm (N + 1) f u hu t

/-- The pairing induction: `‖⟪g, R_{N+m}(s)⟫‖ ≤ |s|^{N+m+1}/(N+m+1)! ‖A^{N+1} f‖ ‖A^m g‖` for every `g`. -/
theorem s3_pair_bound (d : ℕ) (S : Finset (Fin d → ℤ)) (h : (Fin d → ℤ) → ℂ)
    (A : LatticeL2 d →L[ℂ] LatticeL2 d) (hA : IsHopOp d S h A)
    (hsym : ∀ g g' : LatticeL2 d, inner ℂ (A g) g' = inner ℂ g (A g')) (f : LatticeL2 d) (u : ℝ → LatticeL2 d)
    (hu : IsFiniteRangeSolution d S h f u) (N : ℕ)
    (hT : ∀ s : ℝ, ‖u s - taySum d A f (N + 1) s‖ ≤ |s| ^ (N + 1) / ((N + 1).factorial : ℝ) * ‖(A ^ (N + 1)) f‖)
    (m : ℕ) : ∀ (g : LatticeL2 d) (s : ℝ),
      ‖inner ℂ g (u s - taySum d A f (N + m + 1) s)‖ ≤
        |s| ^ (N + m + 1) / ((N + m + 1).factorial : ℝ) * (‖(A ^ (N + 1)) f‖ * ‖(A ^ m) g‖) := by
  induction m with
  | zero =>
    intro g s
    calc ‖inner ℂ g (u s - taySum d A f (N + 0 + 1) s)‖ ≤ ‖g‖ * ‖u s - taySum d A f (N + 1) s‖ :=
          norm_inner_le_norm _ _
      _ ≤ ‖g‖ * (|s| ^ (N + 1) / ((N + 1).factorial : ℝ) * ‖(A ^ (N + 1)) f‖) :=
          mul_le_mul_of_nonneg_left (hT s) (norm_nonneg g)
      _ = |s| ^ (N + 0 + 1) / ((N + 0 + 1).factorial : ℝ) * (‖(A ^ (N + 1)) f‖ * ‖(A ^ 0) g‖) := by
          rw [Nat.add_zero, pow_zero, one_apply_eq_self]
          ring
  | succ m ih =>
    intro g s
    rw [show N + (m + 1) + 1 = N + m + 1 + 1 by omega]
    refine s2_step (N + m + 1) (‖(A ^ (N + 1)) f‖ * ‖(A ^ (m + 1)) g‖)
      (fun s => inner ℂ g (u s - taySum d A f (N + m + 1 + 1) s))
      (fun s => inner ℂ g ((Complex.I • A) (u s - taySum d A f (N + m + 1) s))) ?_ ?_ ?_ s
    · simp only [taySum_zero, hu.1, sub_self, inner_zero_right]
    · intro s
      have hs := (sol_deriv d S h A hA f u hu s).sub (taySum_hasDerivAt d A f (N + m + 1) s)
      rw [← map_sub] at hs
      have hi := (hasDerivAt_const s g).inner ℂ hs
      refine hi.congr_deriv ?_
      rw [inner_zero_left, add_zero]
    · intro s
      rw [smul_apply, inner_smul_right, norm_mul, Complex.norm_I, one_mul, ← hsym, pow_succ A m,
        mul_apply_eq_comp]
      exact ih (A g) s

/-- The coordinate at `x` of the Taylor sum of `δ_y` is the Taylor polynomial `hopTaylor` of `siteDelta d y`. -/
theorem s3_taySum_coord (d : ℕ) (S : Finset (Fin d → ℤ)) (h : (Fin d → ℤ) → ℂ)
    (A : LatticeL2 d →L[ℂ] LatticeL2 d) (hA : IsHopOp d S h A) (y x : Fin d → ℤ) (K : ℕ) (t : ℝ) :
    taySum d A (lp.single 2 y (1 : ℂ) : LatticeL2 d) (K + 1) t x = hopTaylor d S h (siteDelta d y) t K x := by
  simp only [taySum, hopTaylor, lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [OscInt.FiniteRangeAux.powFacts d S h A hA k _ x, (OscInt.FiniteRangePropagationAux.P1.deltaFacts d y).1]

/-- **S3** The pairing bound at a site, given S2, exact blueprint type. -/
theorem momentPairFacts : OscInt.Blueprint.SplitTaylor.MomentPairFacts := by
  intro hS2 d S h hh A hA y u hu t N M x
  have hsym := OscInt.FiniteRangeAux.symmFacts d S h hh A hA
  have hnorm := OscInt.FiniteRangeAux.normFacts d S h A hA hsym
  have hT := hS2 d S h A hA hnorm _ u hu
  have key := s3_pair_bound d S h A hA hsym _ u hu N (fun s => hT s N) (M + 1)
    (lp.single 2 x (1 : ℂ) : LatticeL2 d) t
  have hcoord : inner ℂ (lp.single 2 x (1 : ℂ) : LatticeL2 d)
      (u t - taySum d A (lp.single 2 y (1 : ℂ) : LatticeL2 d) (N + (M + 1) + 1) t) =
      u t x - hopTaylor d S h (siteDelta d y) t (N + M + 1) x := by
    rw [lp.inner_single_left, RCLike.inner_apply, map_one, mul_one, lp.coeFn_sub, Pi.sub_apply,
      show N + (M + 1) + 1 = N + M + 1 + 1 by omega, s3_taySum_coord d S h A hA y x (N + M + 1) t]
  rw [hcoord, show N + (M + 1) + 1 = N + M + 2 by omega] at key
  rw [mul_assoc]
  exact key

end OscInt.SplitTaylorAux
