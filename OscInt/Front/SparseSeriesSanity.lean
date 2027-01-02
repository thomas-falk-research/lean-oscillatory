/-
Copyright (c) 2026 Thomas Falk III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Falk III
SPDX-License-Identifier: Apache-2.0
-/
import OscInt.Statements.SparseSeries
import OscInt.Front.UserSimParts

/-!
# Tests of the SPARSE predicates and consequences of the three statement constants

The tests cover the product and gap branches, the signed tail, rounding on both sides of
zero and clipping at the unit bound. The last test keeps the full lattice data variable.
See the planted copies under docs/replay/plants/2026-12-31-SPARSE.
-/

namespace OscInt.API.SparseSeriesSanity

open OscInt.Statements

/-- Two distinct factors, one perturbed at the tolerance and an interior gap on either side. -/
theorem window_good :
    SparseWindow 2 1 300 {0} (fun k => if k = 0 then Complex.I else 0)
      (fun _ j => if j = 0 then Complex.I else 1)
      (fun _ j => if j = 0 then Complex.I else 1 - 1/100) := by
  refine ⟨by norm_num, by simp, ?_, ?_⟩
  · intro k _
    simp
  · intro _ _ j
    fin_cases j <;> norm_num [norm_div]

theorem missing_gap :
    ¬ SparseWindow 1 1 40 {0} (fun _ => 1) (fun _ _ => 1) (fun _ _ => 1) := by
  intro h
  have a := h.2.2.1 (-1) (by decide)
  norm_num at a

theorem bad_factor :
    ¬ SparseWindow 1 0 40 {0} (fun _ => 1) (fun _ _ => 1) (fun _ _ => 0) := by
  intro h
  have a := (h.2.2.2 0 (by simp) 0).2
  norm_num at a

theorem empty_window :
    SparseWindow 0 0 10 ∅ (fun _ => 0) (fun _ _ => 1) (fun _ _ => 1) := by
  simp [SparseWindow]

theorem negative_order :
    ¬ SparseExterior 0 (1/10) (fun k => if k = -1 then 1 else 0) := by
  intro h
  have a := h.2.2 (-1) (by decide)
  norm_num at a

theorem singular_ratio : ¬ SparseExterior 4 6 (fun _ => 0) := by
  intro h
  have a := h.2.1
  norm_num at a

theorem tail_small (hs : SparseTailStatement) (f : ℤ → ℂ) (A B : ℤ → Fin 2 → ℂ)
    (hw : SparseWindow 2 1 300 {0} f A B) (he : SparseExterior 1 (1/10) f) :
    Summable f ∧ ‖(∑' k, f k) - B 0 0 * B 0 1‖ < 1/25 := by
  obtain ⟨h, bound⟩ := hs 2 1 300 (1/10) {0} f A B hw he
  rw [Finset.sum_singleton, Fin.prod_univ_two] at bound
  refine ⟨h, lt_of_le_of_lt bound ?_⟩
  norm_num [Nat.factorial]

theorem fits_first :
    SparseFits 2 (299900,300100) (399900,400100) (249860,250141)
      ⟨3/10,4/10⟩ (1/10000) := by
  norm_num [SparseFits, SparseCover, SparseSpan, sparseScale, max_def, min_def, abs_eq_max_neg]

theorem fits_crossing :
    SparseFits 2 (-150,50) (499900,500100) (249900,250101)
      ⟨-1/20000,1/2⟩ (1/10000) := by
  norm_num [SparseFits, SparseCover, SparseSpan, sparseScale, max_def, min_def, abs_eq_max_neg]

theorem fits_clipped :
    SparseFits 2 (999900,1000000) (-100,100) (999800,1000000) 1 (1/10000) := by
  norm_num [SparseFits, SparseCover, SparseSpan, sparseScale, max_def, min_def, abs_eq_max_neg]

theorem rounded_inward :
    ¬ SparseFits 2 (299900,300100) (399900,400100) (249860,250140)
      ⟨3/10,4/10⟩ (1/10000) := by
  intro h
  have a := h.2.2.2.2.2.2.2.2.2
  norm_num [sparseScale, min_def, abs_eq_max_neg, max_def] at a

theorem wrong_sign :
    ¬ SparseFits 2 (299900,300100) (-400100,-399900) (249860,250141)
      ⟨3/10,4/10⟩ (1/10000) := by
  intro h
  have a := h.2.2.2.2.2.2.1.2.2
  norm_num [sparseScale, min_def] at a

theorem width_limit : SparseSpan (-6000,4000) ∧ ¬ SparseSpan (-6000,4001) ∧
    ¬ SparseSpan (1,-1) := by unfold SparseSpan; decide

theorem box_read (hs : SparseBoxStatement) (w : ℂ) (hw : ‖w‖ ≤ 1)
    (hr : |w.re - 3/10| ≤ 1/10000) (hi : |w.im - 4/10| ≤ 1/10000) :
    299900 / (10:ℝ)^6 ≤ w.re ∧ w.im ≤ 400100 / (10:ℝ)^6 ∧
      249860 / (10:ℝ)^6 ≤ ‖w‖^2 ∧ ‖w‖^2 ≤ 250141 / (10:ℝ)^6 := by
  obtain ⟨a, b, c⟩ := hs _ _ _ _ _ _ fits_first w hw hr hi
  norm_num [SparseContains, sparseScale] at a b c ⊢
  exact ⟨a.1, b.2, c.1, c.2⟩

theorem read_signed_detector (hs : SparseEntryStatement)
    (d : ℕ) (S : Finset (Fin d → ℤ)) (h : (Fin d → ℤ) → ℂ) (c : (Fin d → ℤ) → GaussianInt)
    (D : ℕ) (hd : 0 < D) (hc : ∀ z ∈ S, h z = GaussianInt.toComplex (c z) / (D : ℂ))
    (her : IsHermitianHopping d S h) (a : ℤ) (b : ℕ) (hb : 0 < b)
    (y x : Fin d → ℤ) (N p : ℕ) (R I P : ℤ × ℤ)
    (fits : SparseFits p R I P
      (GaussianInt.toComplex (gaussTaylorNum d S c D a b y N x) /
        (((b * D : ℕ) : ℂ) ^ N * (N.factorial : ℂ)))
      (hopRadius (gaussMass d S c D) ((a : ℝ) / (b : ℝ)) N)) :
    ∃ u : ℝ → LatticeL2 d, IsFiniteRangeSolution d S h (lp.single 2 y 1) u ∧
      SparseContains p R (u ((a : ℝ) / b) x).re ∧
      SparseContains p I (u ((a : ℝ) / b) x).im ∧
      SparseContains p P (‖u ((a : ℝ) / b) x‖ ^ 2) := by
  obtain ⟨⟨u, hu, _⟩, hbox⟩ := hs d S h c D hd hc her a b hb y x N p R I P fits
  exact ⟨u, hu, hbox u hu⟩

/-- Nonzero tail on both sides. The window is empty and the bound is below one. -/
theorem signed_pair (hs : SparseTailStatement) :
    ‖∑' k : ℤ, if k.natAbs = 1 then (1 : ℂ)/10 else 0‖ ≤ 4/19 := by
  let f := fun k : ℤ => if k.natAbs = 1 then (1 : ℂ)/10 else 0
  have hw : SparseWindow 0 0 10 ∅ f (fun _ _ => 1) (fun _ _ => 1) := by
    simp [SparseWindow, f]
  have he : SparseExterior 0 (1/10) f := by
    refine ⟨by norm_num, by norm_num, ?_⟩
    intro k _
    unfold f
    split
    · next h => rw [h]; norm_num [norm_div]
    · rw [norm_zero]; positivity
  have b := (hs _ _ _ _ _ _ _ _ hw he).2
  norm_num at b
  exact b

open OscInt.Blueprint.UserSim OscInt.UserSimAux

set_option maxHeartbeats 800000 in
/-- Full, asymmetric detector instance. All premises other than the statement are discharged.
Only the previously checked U1, U2 and U3 about data are used. -/
theorem read_real_case (hs : SparseEntryStatement) :
    ∃ u : ℝ → LatticeL2 1, IsFiniteRangeSolution 1 userSimOffsets
        (fun z => -userSimPhysHopping z) (lp.single 2 (fun _ => -2) 1) u ∧
      SparseContains 2 (110297,110298) (u (1/5) (fun _ => -1)).re ∧
      SparseContains 2 (188111,188112) (u (1/5) (fun _ => -1)).im ∧
      SparseContains 2 (47551,47552) (‖u (1/5) (fun _ => -1)‖ ^ 2) := by
  have data := dataFacts
  unfold UsimDataFacts at data
  have a := read_signed_detector hs 1 userSimOffsets _ usimC 6 (by decide) data.2 data.1
    1 5 (by decide) (fun _ => -2) (fun _ => -1) 8 2 (110297,110298) (188111,188112) (47551,47552)
  norm_num only [Int.cast_one, Nat.cast_ofNat] at a
  apply a
  have n := numeratorFacts
  have m := massFacts
  unfold UsimNumeratorFacts at n
  unfold UsimMassFacts at m
  rw [n, m]
  norm_num [SparseFits, SparseCover, SparseSpan, sparseScale, max_def, min_def, abs_eq_max_neg,
    GaussianInt.toComplex_def', Complex.div_re, Complex.div_im, Complex.normSq_apply, hopRadius, Nat.factorial]

end OscInt.API.SparseSeriesSanity
