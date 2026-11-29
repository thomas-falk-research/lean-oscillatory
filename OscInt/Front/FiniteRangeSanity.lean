/-
Copyright (c) 2026 Thomas Falk III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Falk III
SPDX-License-Identifier: Apache-2.0
-/
import OscInt.Statements.FiniteRange
import OscInt.Statements.TriangularAniso
import OscInt.Front.LatticeGroupSanity
import OscInt.Front.LatticeGroupFinal

/-! # Sanity theorems through the batch-FRG statement constants

As for batch LS (lessons 33, 38, 44, 47): every theorem about a draft statement of
`OscInt/Statements/FiniteRange.lean` takes that statement constant as its hypothesis (with FRG-E supplying a solution
for a closed datum), discharges its hypotheses on closed data and concludes its conclusion there. The named hypothesis
`IsHermitianHopping` is shared with the statements and has bite instances. Planted copies: `plants/` of this batch.

Data:
* Hermitian, `d = 1`: `S = {e, −e, 0}`, `h(e) = (1 + 2i)/3`, `h(−e) = (1 − 2i)/3`, `h(0) = 1/5` (distinct, nonzero,
  non-real off the diagonal), `M = 2√5/3 + 1/5 < 17/10`. `d = 2`: the triangular hopping (`h(±e₁) = h(±e₂) = 1/2`,
  `h(±(e₁ + e₂)) = α/2`, every real `α`) and a range-2 complex hopping. `d = 0`: `S = {0}`, `h(0) = r` real.
  The LS data `S = {0, ±e_j}`, `h(±e_j) = 1`, `h(0) = −2d`, every `d`.
* Bites of `IsHermitianHopping`: `−e ∉ S`; `h(−e) = h(e) = i`; `d = 0`, `h(0) = −i`. Bite of the solution notion: the
  constant curve `δ₀` is not a solution for the `d = 1` data.
* Unconditional: `hopApply` of the LS data is `latticeLaplacian` (every `d`), so the two solution notions agree; the
  symbols of the triangular and LS data are `triPhase α` and `2Σ cos k_j − 2d`; `G(0, 0) = 1` for every `d`, `S`, `h`
  (normalisation `(2π)^{−d}` and the box); at `d = 0`, `G(t, n) = exp(i t Σ_S h)`.
* FRG-N: with the LS data and the proved LS-E, every LS solution keeps its norm; norm 1 for the `d = 1`, triangular
  and range-2 data.
* FRG-E: existence (also for non-Hermitian data), and uniqueness: for `S = ∅` every solution is constant.
* FRG-T at the `d = 1` data, datum `δ₀`, `t = ±1/4`, `N = 0, 1`, `x = 0, ±e`: explicit numeric consequences below the
  trivial bound 2; in particular `u(1/4, e) ≠ 0` (`taylor_e_ne_zero`).
* FRG-K: at `d = 0` the solution is `exp(i t r) f`; at `d = 1`, `S = ∅`, `G(t, ·) = δ₀` and `u(t) = f`; with FRG-T,
  `|G(1/4, e) − (i/4) h(e)| ≤ (M/4)²/2` at the `d = 1` data (sees the sign of `t` and of `n·k`).
* What this layer cannot see: the Hermitian hypothesis of FRG-K is not needed for its conclusion (a bounded symbol
  suffices), so no datum shows that it bites (plant record K-b). The signs of `n·k` in `hopKernel` and of `z·k` in
  `hopSymbol` are invisible at `d = 0` and for `S = ∅`; they are seen only relative to FRG-T (`kernel_taylor_e`,
  plant record K-d), not by an unconditional witness.
-/

namespace OscInt.API.FiniteRangeSanity

open OscInt.Statements OscInt.API.LatticeGroupSanity OscInt.API.HypercubicSanity

/-- `‖δ₀‖ = 1` in `ℓ²(ℤ^d)`. -/
theorem norm_delta0 (d : ℕ) : ‖delta0 d‖ = 1 := by
  rw [delta0, lp.norm_single (by norm_num)]
  exact norm_one

/-- `e ≠ −e` in `ℤ¹`. -/
theorem e1_ne_neg : latticeUnit 1 0 ≠ -latticeUnit 1 0 := by
  intro h
  have := congrFun h 0
  simp [latticeUnit] at this

theorem neg_e1_ne_zero : -latticeUnit 1 0 ≠ 0 := neg_ne_zero.mpr latticeUnit_ne_zero

/-- The offset set `{e, −e, 0}` of the `d = 1` data. -/
def hermS1 : Finset (Fin 1 → ℤ) := {latticeUnit 1 0, -latticeUnit 1 0, 0}

/-- The `d = 1` hopping: `h(e) = (1 + 2i)/3`, `h(−e) = (1 − 2i)/3`, `h(0) = 1/5`, zero elsewhere. -/
noncomputable def hermH1 (z : Fin 1 → ℤ) : ℂ :=
  if z = latticeUnit 1 0 then (1 + 2 * Complex.I) / 3 else if z = -latticeUnit 1 0 then (1 - 2 * Complex.I) / 3
    else if z = 0 then 1 / 5 else 0

theorem hermH1_e : hermH1 (latticeUnit 1 0) = (1 + 2 * Complex.I) / 3 := by simp [hermH1]

theorem hermH1_neg_e : hermH1 (-latticeUnit 1 0) = (1 - 2 * Complex.I) / 3 := by
  simp [hermH1, e1_ne_neg.symm]

theorem hermH1_zero : hermH1 0 = 1 / 5 := by
  simp [hermH1, latticeUnit_ne_zero.symm, neg_e1_ne_zero.symm]

theorem e1_mem_hermS1 : latticeUnit 1 0 ∈ hermS1 := by simp [hermS1]

theorem zero_mem_hermS1 : (0 : Fin 1 → ℤ) ∈ hermS1 := by simp [hermS1]

/-- **`IsHermitianHopping` holds for the `d = 1` data.** -/
theorem isHermitian_herm1 : IsHermitianHopping 1 hermS1 hermH1 := by
  intro z hz
  simp only [hermS1, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with rfl | rfl | rfl
  · refine ⟨by simp [hermS1], ?_⟩
    rw [hermH1_neg_e, hermH1_e]
    simp [map_div₀, Complex.conj_I, map_ofNat]
    ring
  · refine ⟨by simp [hermS1], ?_⟩
    rw [neg_neg, hermH1_neg_e, hermH1_e]
    simp [map_div₀, Complex.conj_I, map_ofNat]
  · refine ⟨by simp [hermS1], ?_⟩
    rw [neg_zero, hermH1_zero]
    simp [map_ofNat]

/-- **Bite (a)**: `S = {e}` is not Hermitian (`−e ∉ S`), whatever `h`. -/
theorem not_hermitian_missing : ¬ IsHermitianHopping 1 {latticeUnit 1 0} hermH1 := by
  intro h
  have := (h _ (Finset.mem_singleton_self _)).1
  rw [Finset.mem_singleton] at this
  exact e1_ne_neg this.symm

/-- **Bite (b)**: `S = {e, −e}`, `h(e) = h(−e) = i` is not Hermitian (`h(−e) ≠ conj h(e)`). -/
theorem not_hermitian_conj : ¬ IsHermitianHopping 1 {latticeUnit 1 0, -latticeUnit 1 0} (fun _ => Complex.I) := by
  intro h
  have := (h (latticeUnit 1 0) (by simp)).2
  rw [Complex.conj_I] at this
  have h2 := congrArg Complex.im this
  simp at h2
  norm_num at h2

/-- **Bite (c)**: `d = 0`, `S = {0}`, `h(0) = −i` (a non-real on-site term) is not Hermitian. -/
theorem not_hermitian_onsite : ¬ IsHermitianHopping 0 {0} (fun _ => -Complex.I) := by
  intro h
  have := (h 0 (Finset.mem_singleton_self _)).2
  rw [map_neg, Complex.conj_I, neg_neg] at this
  have h2 := congrArg Complex.im this
  simp at h2
  norm_num at h2

/-- `d = 0`, `S = {0}`, a real on-site value `r` is Hermitian. -/
theorem isHermitian_dim0 (r : ℝ) : IsHermitianHopping 0 {0} (fun _ => (r : ℂ)) := by
  intro z hz
  rw [Finset.mem_singleton] at hz
  subst hz
  exact ⟨by simp, (Complex.conj_ofReal r).symm⟩

/-- The empty offset set is Hermitian. -/
theorem isHermitian_empty (d : ℕ) (h : (Fin d → ℤ) → ℂ) : IsHermitianHopping d ∅ h := by
  intro z hz
  simp at hz

/-- The triangular offsets `±e₁, ±e₂, ±(e₁ + e₂)` in `ℤ²`. -/
def triS : Finset (Fin 2 → ℤ) := {![1, 0], ![-1, 0], ![0, 1], ![0, -1], ![1, 1], ![-1, -1]}

/-- The triangular hopping: `1/2` on `±e₁, ±e₂`, `α/2` on `±(e₁ + e₂)`, zero elsewhere. -/
noncomputable def triH (α : ℝ) (z : Fin 2 → ℤ) : ℂ :=
  if z = ![1, 1] ∨ z = ![-1, -1] then ((α / 2 : ℝ) : ℂ)
    else if z = ![1, 0] ∨ z = ![-1, 0] ∨ z = ![0, 1] ∨ z = ![0, -1] then 1 / 2 else 0

theorem latticeUnit_two_zero : latticeUnit 2 0 = ![1, 0] := by
  funext i; fin_cases i <;> rfl

theorem latticeUnit_two_one : latticeUnit 2 1 = ![0, 1] := by
  funext i; fin_cases i <;> rfl

/-- **`IsHermitianHopping` holds for the triangular hopping**, every real `α`. -/
theorem isHermitian_tri (α : ℝ) : IsHermitianHopping 2 triS (triH α) := by
  intro z hz
  simp only [triS, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;>
    refine ⟨by decide, ?_⟩ <;> simp [triH, map_ofNat]

/-- A range-2 complex hopping in `ℤ²`: `h(2, 1) = 1 + i`, `h(−2, −1) = 1 − i`, `h(1, −2) = (2 + 3i)/7`,
`h(−1, 2) = (2 − 3i)/7`. -/
def rangeTwoS : Finset (Fin 2 → ℤ) := {![2, 1], ![-2, -1], ![1, -2], ![-1, 2]}

noncomputable def rangeTwoH (z : Fin 2 → ℤ) : ℂ :=
  if z = ![2, 1] then 1 + Complex.I else if z = ![-2, -1] then 1 - Complex.I
    else if z = ![1, -2] then (2 + 3 * Complex.I) / 7 else if z = ![-1, 2] then (2 - 3 * Complex.I) / 7 else 0

/-- **`IsHermitianHopping` holds for the range-2 data.** -/
theorem isHermitian_rangeTwo : IsHermitianHopping 2 rangeTwoS rangeTwoH := by
  intro z hz
  simp only [rangeTwoS, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with rfl | rfl | rfl | rfl <;> refine ⟨by decide, ?_⟩ <;>
    simp [rangeTwoH, map_div₀, Complex.conj_I, map_ofNat] <;> ring

/-- The LS offsets `{0} ∪ {e_j} ∪ {−e_j}`. -/
def lsS (d : ℕ) : Finset (Fin d → ℤ) :=
  insert 0 (Finset.univ.image (latticeUnit d) ∪ Finset.univ.image (fun j => -latticeUnit d j))

/-- The LS hopping: `h(0) = −2d`, `1` elsewhere (only `h(±e_j) = 1` enters). -/
noncomputable def lsH (d : ℕ) (z : Fin d → ℤ) : ℂ := if z = 0 then -(2 * (d : ℂ)) else 1

theorem latticeUnit_self (d : ℕ) (j : Fin d) : latticeUnit d j j = 1 := by simp [latticeUnit]

theorem latticeUnit_ne_zero' (d : ℕ) (j : Fin d) : latticeUnit d j ≠ 0 := by
  intro h
  have := congrFun h j
  rw [latticeUnit_self] at this
  simp at this

theorem latticeUnit_injective (d : ℕ) : Function.Injective (latticeUnit d) := by
  intro i j h
  have := congrFun h i
  rw [latticeUnit_self] at this
  by_contra hij
  simp [latticeUnit, hij] at this

theorem latticeUnit_ne_neg (d : ℕ) (i j : Fin d) : latticeUnit d i ≠ -latticeUnit d j := by
  intro h
  have := congrFun h i
  rw [latticeUnit_self] at this
  simp only [latticeUnit, Pi.neg_apply, Pi.single_apply] at this
  split_ifs at this
  omega

/-- A sum over the LS offsets. -/
theorem sum_lsS (d : ℕ) (F : (Fin d → ℤ) → ℂ) :
    ∑ z ∈ lsS d, F z = F 0 + ∑ j, F (latticeUnit d j) + ∑ j, F (-latticeUnit d j) := by
  have h0 : (0 : Fin d → ℤ) ∉ Finset.univ.image (latticeUnit d) ∪ Finset.univ.image (fun j => -latticeUnit d j) := by
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, not_or, not_exists]
    exact ⟨fun j => latticeUnit_ne_zero' d j, fun j => neg_ne_zero.mpr (latticeUnit_ne_zero' d j)⟩
  have hdisj : Disjoint (Finset.univ.image (latticeUnit d)) (Finset.univ.image (fun j => -latticeUnit d j)) := by
    rw [Finset.disjoint_left]
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    rintro _ ⟨i, rfl⟩ j hj
    exact latticeUnit_ne_neg d i j hj.symm
  have hinj : Function.Injective (fun j => -latticeUnit d j) := fun i j h => latticeUnit_injective d (neg_inj.mp h)
  rw [lsS, Finset.sum_insert h0, Finset.sum_union hdisj, Finset.sum_image (latticeUnit_injective d).injOn,
    Finset.sum_image hinj.injOn, add_assoc]

/-- **Bridge**: for the LS data, `hopApply` is the lattice Laplacian, every `d`. -/
theorem hopApply_ls (d : ℕ) : hopApply d (lsS d) (lsH d) = latticeLaplacian d := by
  funext g x
  rw [hopApply, sum_lsS, latticeLaplacian, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  simp only [lsH, ↓reduceIte, latticeUnit_ne_zero', neg_eq_zero, one_mul, sub_zero, sub_neg_eq_add,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- For the LS data the two solution notions agree. -/
theorem solution_iff_ls (d : ℕ) (f : LatticeL2 d) (u : ℝ → LatticeL2 d) :
    IsFiniteRangeSolution d (lsS d) (lsH d) f u ↔ IsLatticeSchrodingerSolution d f u := by
  simp only [IsFiniteRangeSolution, IsLatticeSchrodingerSolution, hopApply_ls]

/-- **`IsHermitianHopping` holds for the LS data**, every `d`. -/
theorem isHermitian_ls (d : ℕ) : IsHermitianHopping d (lsS d) (lsH d) := by
  intro z hz
  refine ⟨?_, ?_⟩
  · simp only [lsS, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hz ⊢
    rcases hz with rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩
    · exact Or.inl neg_zero
    · exact Or.inr (Or.inr ⟨j, rfl⟩)
    · exact Or.inr (Or.inl ⟨j, (neg_neg _).symm⟩)
  · simp only [lsH, neg_eq_zero]
    split_ifs <;> simp [map_ofNat]

/-- **FRG-N with the LS bridge**: every LS solution keeps its norm, every `d`. -/
theorem ls_norm (hN : FiniteRangeNormStatement) (d : ℕ) (f : LatticeL2 d) (u : ℝ → LatticeL2 d)
    (hu : IsLatticeSchrodingerSolution d f u) (t : ℝ) : ‖u t‖ = ‖f‖ :=
  hN d (lsS d) (lsH d) (isHermitian_ls d) f u ((solution_iff_ls d f u).2 hu) t

/-- **FRG-N with the proved LS-E**: the LS solution with datum `δ₀` has norm `1` at every time, every `d`. -/
theorem ls_norm_delta0 (hN : FiniteRangeNormStatement) (d : ℕ) :
    ∃ u : ℝ → LatticeL2 d, IsLatticeSchrodingerSolution d (delta0 d) u ∧ ∀ t, ‖u t‖ = 1 := by
  obtain ⟨u, hu⟩ := OscInt.API.latticeSchrodingerExists d (delta0 d)
  exact ⟨u, hu, fun t => (ls_norm hN d _ u hu t).trans (norm_delta0 d)⟩


/-- **Symbol of the LS data**: `P(k) = 2 Σ_j cos k_j − 2d`. -/
theorem hopSymbol_ls (d : ℕ) (k : Fin d → ℝ) :
    hopSymbol d (lsS d) (lsH d) k = ((2 * ∑ j, Real.cos (k j) - 2 * d : ℝ) : ℂ) := by
  have e1 : ∀ j, ∑ i, ((latticeUnit d j i : ℤ) : ℝ) * k i = k j := fun j => by
    simp [latticeUnit, Pi.single_apply]
  have e2 : ∀ j, ∑ i, (((-latticeUnit d j) i : ℤ) : ℝ) * k i = -k j := fun j => by
    simp [latticeUnit, Pi.single_apply]
  have hc : ∀ j, Complex.exp (-(↑(k j) * Complex.I)) + Complex.exp (-(↑(-k j) * Complex.I)) =
      2 * Complex.cos ↑(k j) := fun j => by
    rw [Complex.ofReal_neg, neg_mul, neg_neg, Complex.two_cos, neg_mul, add_comm]
  rw [hopSymbol, sum_lsS]
  simp only [lsH, ↓reduceIte, latticeUnit_ne_zero', neg_eq_zero, one_mul, e1, e2, Pi.zero_apply,
    Int.cast_zero, zero_mul, Finset.sum_const_zero, Complex.ofReal_zero, neg_zero, Complex.exp_zero, mul_one]
  rw [add_assoc, ← Finset.sum_add_distrib]
  simp only [hc, ← Finset.mul_sum]
  push_cast
  ring

/-- **Symbol of the triangular data**: `P(k) = triPhase α (k₁, k₂)`. -/
theorem hopSymbol_tri (α : ℝ) (k : Fin 2 → ℝ) : hopSymbol 2 triS (triH α) k = (triPhase α (k 0, k 1) : ℂ) := by
  rw [hopSymbol, triS, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [triH, triPhase, Fin.sum_univ_two]
  simp
  rw [Complex.cos.eq_1, Complex.cos.eq_1, Complex.cos.eq_1]
  simp only [neg_mul, neg_add, neg_neg, add_mul]
  ring

/-- `H δ₀ (x) = h(x)` for `x ∈ S`, `0` otherwise. -/
theorem hopApply_delta0 (d : ℕ) (S : Finset (Fin d → ℤ)) (h : (Fin d → ℤ) → ℂ) (x : Fin d → ℤ) :
    hopApply d S h (fun y => (delta0 d : (Fin d → ℤ) → ℂ) y) x = if x ∈ S then h x else 0 := by
  simp only [hopApply, delta0_apply, sub_eq_zero, mul_ite, mul_one, mul_zero]
  exact Finset.sum_ite_eq S x h

/-- The FRG-T Taylor sum at `N = 0` for the datum `δ₀`. -/
theorem taylorSum_zero (d : ℕ) (S : Finset (Fin d → ℤ)) (h : (Fin d → ℤ) → ℂ) (t : ℝ) (x : Fin d → ℤ) :
    ∑ k ∈ Finset.range (0 + 1), (Complex.I * t) ^ k / (k.factorial : ℂ) *
      (hopApply d S h)^[k] (fun y => (delta0 d : (Fin d → ℤ) → ℂ) y) x = if x = 0 then 1 else 0 := by
  simp [delta0_apply]

/-- The FRG-T Taylor sum at `N = 1` for the datum `δ₀`: `δ₀(x) + i t (H δ₀)(x)`. -/
theorem taylorSum_one (d : ℕ) (S : Finset (Fin d → ℤ)) (h : (Fin d → ℤ) → ℂ) (t : ℝ) (x : Fin d → ℤ) :
    ∑ k ∈ Finset.range (1 + 1), (Complex.I * t) ^ k / (k.factorial : ℂ) *
      (hopApply d S h)^[k] (fun y => (delta0 d : (Fin d → ℤ) → ℂ) y) x =
        (if x = 0 then 1 else 0) + Complex.I * t * (if x ∈ S then h x else 0) := by
  rw [Finset.sum_range_succ, taylorSum_zero, Function.iterate_one, hopApply_delta0]
  simp

/-- `‖(1 ± 2i)/3‖ = √5/3`. -/
theorem norm_hermH1_e : ‖(1 + 2 * Complex.I) / 3‖ = Real.sqrt 5 / 3 := by
  rw [norm_div, Complex.norm_eq_sqrt_sq_add_sq]
  norm_num

theorem norm_hermH1_neg_e : ‖(1 - 2 * Complex.I) / 3‖ = Real.sqrt 5 / 3 := by
  rw [norm_div, Complex.norm_eq_sqrt_sq_add_sq]
  norm_num

/-- `M = 2√5/3 + 1/5` for the `d = 1` data. -/
theorem hopMass_herm1 : hopMass 1 hermS1 hermH1 = 2 * Real.sqrt 5 / 3 + 1 / 5 := by
  have hn1 : latticeUnit 1 0 ∉ ({-latticeUnit 1 0, 0} : Finset (Fin 1 → ℤ)) := by
    simp [e1_ne_neg, latticeUnit_ne_zero]
  have hn2 : -latticeUnit 1 0 ∉ ({0} : Finset (Fin 1 → ℤ)) := by simp [latticeUnit_ne_zero]
  rw [hopMass, hermS1, Finset.sum_insert hn1, Finset.sum_insert hn2, Finset.sum_singleton, hermH1_e, hermH1_neg_e,
    hermH1_zero, norm_hermH1_e, norm_hermH1_neg_e]
  norm_num
  ring

/-- `M < 17/10`. -/
theorem hopMass_herm1_lt : hopMass 1 hermS1 hermH1 < 17 / 10 := by
  rw [hopMass_herm1]
  have : Real.sqrt 5 < 9 / 4 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  linarith

theorem hopMass_herm1_pos : 0 < hopMass 1 hermS1 hermH1 := by
  rw [hopMass_herm1]; positivity

/-- **Bite: the derivative clause is not vacuous.** The constant curve `δ₀` is not a solution for the `d = 1` data:
its derivative is `0`, but `i (H δ₀)(0) = i/5`. -/
theorem const_not_solution_herm1 : ¬ IsFiniteRangeSolution 1 hermS1 hermH1 (delta0 1) (fun _ => delta0 1) := by
  rintro ⟨-, h⟩
  obtain ⟨w, hw, hwx⟩ := h 0
  have h0 : w = 0 := (hasDerivAt_const (0 : ℝ) (delta0 1)).unique hw |>.symm
  have hx := hwx 0
  rw [h0, hopApply_delta0, ite_eq_left zero_mem_hermS1, hermH1_zero] at hx
  have := congrArg Complex.im hx
  simp at this

/-- A zero hopping on `S` (in particular `S = ∅`): the constant curve is a solution. -/
theorem const_solution (d : ℕ) (S : Finset (Fin d → ℤ)) (h : (Fin d → ℤ) → ℂ) (hz : ∀ z ∈ S, h z = 0)
    (f : LatticeL2 d) : IsFiniteRangeSolution d S h f (fun _ => f) := by
  refine ⟨rfl, fun t => ⟨0, hasDerivAt_const t f, fun x => ?_⟩⟩
  rw [hopApply, Finset.sum_eq_zero (fun z hz' => by rw [hz z hz', zero_mul]), mul_zero]
  rfl

/-- **FRG-E**: the `d = 1` data with datum `δ₀` has a solution. -/
theorem exists_herm1 (hE : FiniteRangeExistsUniqueStatement) :
    ∃ u : ℝ → LatticeL2 1, IsFiniteRangeSolution 1 hermS1 hermH1 (delta0 1) u :=
  (hE 1 hermS1 hermH1 (delta0 1)).exists

/-- **FRG-E without a Hermitian hypothesis**: the bite data `S = {e}` and `d = 0`, `h(0) = −i` have solutions. -/
theorem exists_nonhermitian (hE : FiniteRangeExistsUniqueStatement) :
    (∃ u : ℝ → LatticeL2 1, IsFiniteRangeSolution 1 {latticeUnit 1 0} hermH1 (delta0 1) u) ∧
      ∃ u : ℝ → LatticeL2 0, IsFiniteRangeSolution 0 {0} (fun _ => -Complex.I) (delta0 0) u :=
  ⟨(hE 1 _ _ _).exists, (hE 0 _ _ _).exists⟩

/-- **FRG-E, uniqueness**: two solutions for the `d = 1` data with the same datum agree. -/
theorem unique_herm1 (hE : FiniteRangeExistsUniqueStatement) (f : LatticeL2 1) (u v : ℝ → LatticeL2 1)
    (hu : IsFiniteRangeSolution 1 hermS1 hermH1 f u) (hv : IsFiniteRangeSolution 1 hermS1 hermH1 f v) : u = v :=
  (hE 1 hermS1 hermH1 f).unique hu hv

/-- **FRG-E, uniqueness used concretely**: for `S = ∅` (values of `h` off `S` do not enter) every solution is
constant. -/
theorem empty_unique_const (hE : FiniteRangeExistsUniqueStatement) (f : LatticeL2 1) (u : ℝ → LatticeL2 1)
    (hu : IsFiniteRangeSolution 1 ∅ hermH1 f u) : u = fun _ => f :=
  (hE 1 ∅ hermH1 f).unique hu (const_solution 1 ∅ hermH1 (by simp) f)

/-- **FRG-N with FRG-E**: the solution for the `d = 1` data with datum `δ₀` has norm `1` at every time. -/
theorem norm_herm1 (hE : FiniteRangeExistsUniqueStatement) (hN : FiniteRangeNormStatement) :
    ∃ u : ℝ → LatticeL2 1, IsFiniteRangeSolution 1 hermS1 hermH1 (delta0 1) u ∧ ∀ t, ‖u t‖ = 1 := by
  obtain ⟨u, hu⟩ := exists_herm1 hE
  exact ⟨u, hu, fun t => (hN 1 hermS1 hermH1 isHermitian_herm1 (delta0 1) u hu t).trans (norm_delta0 1)⟩

/-- **FRG-N with FRG-E** for the triangular data (every `α`) and the range-2 data, datum `δ₀`, at `t = 3`. -/
theorem norm_tri_rangeTwo (hE : FiniteRangeExistsUniqueStatement) (hN : FiniteRangeNormStatement) (α : ℝ) :
    (∃ u : ℝ → LatticeL2 2, IsFiniteRangeSolution 2 triS (triH α) (delta0 2) u ∧ ‖u 3‖ = 1) ∧
      ∃ u : ℝ → LatticeL2 2, IsFiniteRangeSolution 2 rangeTwoS rangeTwoH (delta0 2) u ∧ ‖u 3‖ = 1 := by
  obtain ⟨u, hu⟩ := (hE 2 triS (triH α) (delta0 2)).exists
  obtain ⟨v, hv⟩ := (hE 2 rangeTwoS rangeTwoH (delta0 2)).exists
  exact ⟨⟨u, hu, (hN 2 triS (triH α) (isHermitian_tri α) (delta0 2) u hu 3).trans (norm_delta0 2)⟩,
    ⟨v, hv, (hN 2 rangeTwoS rangeTwoH isHermitian_rangeTwo (delta0 2) v hv 3).trans (norm_delta0 2)⟩⟩

/-- **FRG-T with FRG-E** at `N = 0`, `t = 1/4`, `x = 0`: `|u(1/4, 0) − 1| ≤ M/4`. -/
theorem taylor_zero_origin (hE : FiniteRangeExistsUniqueStatement) (hT : FiniteRangeTaylorStatement) :
    ∃ u : ℝ → LatticeL2 1, IsFiniteRangeSolution 1 hermS1 hermH1 (delta0 1) u ∧
      ‖u (1 / 4) 0 - 1‖ ≤ (2 * Real.sqrt 5 / 3 + 1 / 5) / 4 := by
  obtain ⟨u, hu⟩ := exists_herm1 hE
  refine ⟨u, hu, ?_⟩
  have h := hT 1 hermS1 hermH1 isHermitian_herm1 (delta0 1) u hu (1 / 4) 0 0
  rw [taylorSum_zero, ite_eq_left rfl, hopMass_herm1, norm_delta0, abs_of_pos (by norm_num)] at h
  refine h.trans_eq ?_
  norm_num
  ring

/-- **FRG-T with FRG-E** at a negative time, `N = 0`, `t = −1/4`, `x = 0`: `|u(−1/4, 0) − 1| ≤ M/4`. -/
theorem taylor_zero_origin_neg (hE : FiniteRangeExistsUniqueStatement) (hT : FiniteRangeTaylorStatement) :
    ∃ u : ℝ → LatticeL2 1, IsFiniteRangeSolution 1 hermS1 hermH1 (delta0 1) u ∧
      ‖u (-1 / 4) 0 - 1‖ ≤ (2 * Real.sqrt 5 / 3 + 1 / 5) / 4 := by
  obtain ⟨u, hu⟩ := exists_herm1 hE
  refine ⟨u, hu, ?_⟩
  have h := hT 1 hermS1 hermH1 isHermitian_herm1 (delta0 1) u hu (-1 / 4) 0 0
  rw [taylorSum_zero, ite_eq_left rfl, hopMass_herm1, norm_delta0, abs_of_neg (by norm_num)] at h
  refine h.trans_eq ?_
  norm_num
  ring

/-- **FRG-T with FRG-E** at `N = 1`, `t = 1/4`, `x = e`: `|u(1/4, e) − (i/4) h(e)| ≤ (M/4)²/2`. -/
theorem taylor_one_e (hE : FiniteRangeExistsUniqueStatement) (hT : FiniteRangeTaylorStatement) :
    ∃ u : ℝ → LatticeL2 1, IsFiniteRangeSolution 1 hermS1 hermH1 (delta0 1) u ∧
      ‖u (1 / 4) (latticeUnit 1 0) - Complex.I / 4 * ((1 + 2 * Complex.I) / 3)‖ ≤
        ((2 * Real.sqrt 5 / 3 + 1 / 5) / 4) ^ 2 / 2 := by
  obtain ⟨u, hu⟩ := exists_herm1 hE
  refine ⟨u, hu, ?_⟩
  have h := hT 1 hermS1 hermH1 isHermitian_herm1 (delta0 1) u hu (1 / 4) 1 (latticeUnit 1 0)
  rw [taylorSum_one, ite_eq_right latticeUnit_ne_zero, ite_eq_left e1_mem_hermS1, hermH1_e, hopMass_herm1, norm_delta0,
    abs_of_pos (by norm_num)] at h
  calc _ = ‖u (1 / 4) (latticeUnit 1 0) -
        (0 + Complex.I * ((1 / 4 : ℝ) : ℂ) * ((1 + 2 * Complex.I) / 3))‖ := by push_cast; ring_nf
    _ ≤ _ := h
    _ = _ := by norm_num; ring

/-- **FRG-T with FRG-E** at `N = 1`, `t = −1/4`, `x = e`: `|u(−1/4, e) + (i/4) h(e)| ≤ (M/4)²/2`. -/
theorem taylor_one_e_neg (hE : FiniteRangeExistsUniqueStatement) (hT : FiniteRangeTaylorStatement) :
    ∃ u : ℝ → LatticeL2 1, IsFiniteRangeSolution 1 hermS1 hermH1 (delta0 1) u ∧
      ‖u (-1 / 4) (latticeUnit 1 0) + Complex.I / 4 * ((1 + 2 * Complex.I) / 3)‖ ≤
        ((2 * Real.sqrt 5 / 3 + 1 / 5) / 4) ^ 2 / 2 := by
  obtain ⟨u, hu⟩ := exists_herm1 hE
  refine ⟨u, hu, ?_⟩
  have h := hT 1 hermS1 hermH1 isHermitian_herm1 (delta0 1) u hu (-1 / 4) 1 (latticeUnit 1 0)
  rw [taylorSum_one, ite_eq_right latticeUnit_ne_zero, ite_eq_left e1_mem_hermS1, hermH1_e, hopMass_herm1, norm_delta0,
    abs_of_neg (by norm_num)] at h
  calc _ = ‖u (-1 / 4) (latticeUnit 1 0) -
        (0 + Complex.I * ((-1 / 4 : ℝ) : ℂ) * ((1 + 2 * Complex.I) / 3))‖ := by push_cast; ring_nf
    _ ≤ _ := h
    _ = _ := by norm_num; ring

/-- **FRG-T with FRG-E** at `N = 1`, `t = 1/4`, `x = −e`: `|u(1/4, −e) − (i/4) h(−e)| ≤ (M/4)²/2` (separates `h(e)`
from `h(−e) = conj h(e)`). -/
theorem taylor_one_neg_e (hE : FiniteRangeExistsUniqueStatement) (hT : FiniteRangeTaylorStatement) :
    ∃ u : ℝ → LatticeL2 1, IsFiniteRangeSolution 1 hermS1 hermH1 (delta0 1) u ∧
      ‖u (1 / 4) (-latticeUnit 1 0) - Complex.I / 4 * ((1 - 2 * Complex.I) / 3)‖ ≤
        ((2 * Real.sqrt 5 / 3 + 1 / 5) / 4) ^ 2 / 2 := by
  obtain ⟨u, hu⟩ := exists_herm1 hE
  refine ⟨u, hu, ?_⟩
  have hm : -latticeUnit 1 0 ∈ hermS1 := by simp [hermS1]
  have h := hT 1 hermS1 hermH1 isHermitian_herm1 (delta0 1) u hu (1 / 4) 1 (-latticeUnit 1 0)
  rw [taylorSum_one, ite_eq_right neg_e1_ne_zero, ite_eq_left hm, hermH1_neg_e, hopMass_herm1, norm_delta0,
    abs_of_pos (by norm_num)] at h
  calc _ = ‖u (1 / 4) (-latticeUnit 1 0) -
        (0 + Complex.I * ((1 / 4 : ℝ) : ℂ) * ((1 - 2 * Complex.I) / 3))‖ := by push_cast; ring_nf
    _ ≤ _ := h
    _ = _ := by norm_num; ring

/-- **FRG-T with FRG-E** at `N = 1`, `t = 1/4`, `x = 0`: `|u(1/4, 0) − (1 + i/20)| ≤ (M/4)²/2`. -/
theorem taylor_one_origin (hE : FiniteRangeExistsUniqueStatement) (hT : FiniteRangeTaylorStatement) :
    ∃ u : ℝ → LatticeL2 1, IsFiniteRangeSolution 1 hermS1 hermH1 (delta0 1) u ∧
      ‖u (1 / 4) 0 - (1 + Complex.I / 20)‖ ≤ ((2 * Real.sqrt 5 / 3 + 1 / 5) / 4) ^ 2 / 2 := by
  obtain ⟨u, hu⟩ := exists_herm1 hE
  refine ⟨u, hu, ?_⟩
  have h := hT 1 hermS1 hermH1 isHermitian_herm1 (delta0 1) u hu (1 / 4) 1 0
  rw [taylorSum_one, ite_eq_left rfl, ite_eq_left zero_mem_hermS1, hermH1_zero, hopMass_herm1, norm_delta0,
    abs_of_pos (by norm_num)] at h
  calc _ = ‖u (1 / 4) 0 - (1 + Complex.I * ((1 / 4 : ℝ) : ℂ) * (1 / 5))‖ := by push_cast; ring_nf
    _ ≤ _ := h
    _ = _ := by norm_num; ring

/-- The FRG-T bounds above are below the trivial bound 2 (indeed below `1/2` and `1/10`). -/
theorem taylor_bounds_nontrivial :
    (2 * Real.sqrt 5 / 3 + 1 / 5) / 4 < 1 / 2 ∧ ((2 * Real.sqrt 5 / 3 + 1 / 5) / 4) ^ 2 / 2 < 1 / 10 := by
  have h := hopMass_herm1_lt
  have h0 := hopMass_herm1_pos
  rw [hopMass_herm1] at h h0
  constructor
  · linarith
  · nlinarith

/-- **FRG-T with FRG-E**: the bound at `x = e` is strong enough to show that the solution has left the origin,
`u(1/4, e) ≠ 0` (`|(i/4) h(e)| = √5/12 > (M/4)²/2`). -/
theorem taylor_e_ne_zero (hE : FiniteRangeExistsUniqueStatement) (hT : FiniteRangeTaylorStatement) :
    ∃ u : ℝ → LatticeL2 1, IsFiniteRangeSolution 1 hermS1 hermH1 (delta0 1) u ∧ u (1 / 4) (latticeUnit 1 0) ≠ 0 := by
  obtain ⟨u, hu, hb⟩ := taylor_one_e hE hT
  refine ⟨u, hu, fun h0 => ?_⟩
  rw [h0, zero_sub, norm_neg, norm_mul, norm_hermH1_e, norm_div, Complex.norm_I, Complex.norm_ofNat] at hb
  have h1 := taylor_bounds_nontrivial.2
  have h5 : (2 : ℝ) < Real.sqrt 5 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  linarith

/-- **Unconditional**: `G(0, 0) = 1` for every `d`, `S`, `h` (pins the normalisation `(2π)^{−d}` and the box). -/
theorem hopKernel_zero_zero (d : ℕ) (S : Finset (Fin d → ℤ)) (h : (Fin d → ℤ) → ℂ) : hopKernel d S h 0 0 = 1 := by
  simp only [hopKernel, Complex.ofReal_zero, zero_mul, Pi.zero_apply, Int.cast_zero, Finset.sum_const_zero,
    add_zero, Complex.exp_zero, MeasureTheory.setIntegral_const]
  rw [MeasureTheory.measureReal_def, hypercubeBox_volume, ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity)]
  have hpos : (((2 * Real.pi) ^ d : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : ((2 * Real.pi) ^ d : ℝ) ≠ 0)
  rw [Complex.real_smul, mul_one]
  exact inv_mul_cancel₀ hpos

/-- **Unconditional**: at `d = 0` the kernel is `G(t, n) = exp(i t Σ_{z ∈ S} h(z))` (one site, box of measure 1). -/
theorem hopKernel_dim0 (S : Finset (Fin 0 → ℤ)) (h : (Fin 0 → ℤ) → ℂ) (t : ℝ) (n : Fin 0 → ℤ) :
    hopKernel 0 S h t n = Complex.exp (↑t * (∑ z ∈ S, h z) * Complex.I) := by
  simp only [hopKernel, hopSymbol, Finset.univ_eq_empty, Finset.sum_empty, Complex.ofReal_zero, add_zero,
    MeasureTheory.setIntegral_const]
  rw [MeasureTheory.measureReal_def, hypercubeBox_volume]
  simp

/-- **FRG-K** at `d = 0`, `S = {0}`, `h(0) = 1/3`: every solution is `u(t, 0) = exp(i t/3) f(0)`. -/
theorem kernel_dim0 (hK : FiniteRangeKernelStatement) (f : LatticeL2 0) (u : ℝ → LatticeL2 0)
    (hu : IsFiniteRangeSolution 0 {0} (fun _ => ((1 / 3 : ℝ) : ℂ)) f u) (t : ℝ) :
    u t 0 = Complex.exp (↑t * (1 / 3) * Complex.I) * f 0 := by
  have h := (hK 0 {0} (fun _ => ((1 / 3 : ℝ) : ℂ)) (isHermitian_dim0 (1 / 3)) f u hu t 0).2
  rw [tsum_eq_single 0 (fun y hy => absurd (Subsingleton.elim y 0) hy), hopKernel_dim0, Finset.sum_singleton] at h
  rw [h]
  push_cast
  ring_nf

/-- **FRG-K with FRG-E** at `d = 0`, `h(0) = 1/3`, datum `δ₀`: `u(t, 0) = exp(i t/3)`. -/
theorem kernel_dim0_delta (hE : FiniteRangeExistsUniqueStatement) (hK : FiniteRangeKernelStatement) :
    ∃ u : ℝ → LatticeL2 0, IsFiniteRangeSolution 0 {0} (fun _ => ((1 / 3 : ℝ) : ℂ)) (delta0 0) u ∧
      ∀ t : ℝ, u t 0 = Complex.exp (↑t * (1 / 3) * Complex.I) := by
  obtain ⟨u, hu⟩ := (hE 0 {0} (fun _ => ((1 / 3 : ℝ) : ℂ)) (delta0 0)).exists
  refine ⟨u, hu, fun t => ?_⟩
  rw [kernel_dim0 hK _ u hu t, delta0_apply, ite_eq_left rfl, mul_one]

/-- **FRG-K** at `d = 1`, `S = ∅` (values of `h` off `S` do not enter): `G(t, ·) = δ₀` at every time. -/
theorem kernel_empty (hK : FiniteRangeKernelStatement) (t : ℝ) (n : Fin 1 → ℤ) :
    hopKernel 1 ∅ hermH1 t n = if n = 0 then 1 else 0 := by
  have h := (hK 1 ∅ hermH1 (isHermitian_empty 1 hermH1) (delta0 1) _
    (const_solution 1 ∅ hermH1 (by simp) (delta0 1)) t n).2
  rw [tsum_eq_single 0 (fun y hy => by simp [delta0_apply, hy]), delta0_apply, delta0_apply, ite_eq_left rfl,
    mul_one, sub_zero] at h
  exact h.symm

/-- **FRG-K** at `d = 1`, `S = ∅`: every solution is constant, `u(t) = f`. -/
theorem kernel_empty_const (hK : FiniteRangeKernelStatement) (f : LatticeL2 1) (u : ℝ → LatticeL2 1)
    (hu : IsFiniteRangeSolution 1 ∅ hermH1 f u) (t : ℝ) : u t = f := by
  refine lp.ext (funext fun x => ?_)
  have h1 := (hK 1 ∅ hermH1 (isHermitian_empty 1 hermH1) f u hu t x).2
  have h2 := (hK 1 ∅ hermH1 (isHermitian_empty 1 hermH1) f _ (const_solution 1 ∅ hermH1 (by simp) f) t x).2
  exact h1.trans h2.symm

/-- **FRG-K with FRG-E** at the `d = 1` data, `t = 0`: `G(0, x) = δ₀(x)`. -/
theorem kernel_zero_time_herm1 (hE : FiniteRangeExistsUniqueStatement) (hK : FiniteRangeKernelStatement)
    (x : Fin 1 → ℤ) : hopKernel 1 hermS1 hermH1 0 x = if x = 0 then 1 else 0 := by
  obtain ⟨u, hu⟩ := exists_herm1 hE
  have h := (hK 1 hermS1 hermH1 isHermitian_herm1 (delta0 1) u hu 0 x).2
  rw [hu.1, tsum_eq_single 0 (fun y hy => by simp [delta0_apply, hy]), delta0_apply, delta0_apply, ite_eq_left rfl,
    mul_one, sub_zero] at h
  exact h.symm

/-- **FRG-K with FRG-T and FRG-E** at the `d = 1` data: `|G(1/4, e) − (i/4) h(e)| ≤ (M/4)²/2`. With `G(−t, ·)` or
`G(t, −·)` in place of `G(t, ·)` the left side would be at least `√5/6 − (M/4)²/2` or `1/3 − (M/4)²/2`. -/
theorem kernel_taylor_e (hE : FiniteRangeExistsUniqueStatement) (hK : FiniteRangeKernelStatement)
    (hT : FiniteRangeTaylorStatement) :
    ‖hopKernel 1 hermS1 hermH1 (1 / 4) (latticeUnit 1 0) - Complex.I / 4 * ((1 + 2 * Complex.I) / 3)‖ ≤
      ((2 * Real.sqrt 5 / 3 + 1 / 5) / 4) ^ 2 / 2 := by
  obtain ⟨u, hu, hb⟩ := taylor_one_e hE hT
  have h := (hK 1 hermS1 hermH1 isHermitian_herm1 (delta0 1) u hu (1 / 4) (latticeUnit 1 0)).2
  rw [tsum_eq_single 0 (fun y hy => by simp [delta0_apply, hy]), delta0_apply, ite_eq_left rfl, mul_one,
    sub_zero] at h
  rwa [h] at hb

end OscInt.API.FiniteRangeSanity
