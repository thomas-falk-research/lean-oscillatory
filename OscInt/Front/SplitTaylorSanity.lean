/-
Copyright (c) 2026 Thomas Falk III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Falk III
SPDX-License-Identifier: Apache-2.0
-/
import OscInt.Statements.SplitTaylor
import OscInt.Front.FiniteRangePropagationSanity
import OscInt.Front.FiniteRangePropagationFinal
import OscInt.Front.FiniteRangeFinal

/-! # Sanity theorems through the batch-SPLIT statement constants

As for batches FRG and PRP (lessons 33, 38, 44, 47): every theorem about a draft statement of
`OscInt/Statements/SplitTaylor.lean` takes that statement constant as its hypothesis, discharges its hypotheses on
closed data and concludes its conclusion there. No theorem here proves, or uses a proof of, SPLIT-T, SPLIT-G or RES-M,
or a lemma of their route (self-adjointness of `H`, the walk identity in general, the integral form of the Taylor
remainder, the Cauchy–Schwarz step): the identities are checked only on closed data, by computation. The proved
batch-FRG and PRP theorems (`OscInt.API.finiteRangeExistsUnique`, `finiteRangeRecurrence`) and the explicit one-site
solutions of the PRP sanity layer (`expSol`) supply solutions and values. Planted copies: `plants/` of this batch.

Data:
* `d = 1`, Hermitian (batches FRG and PRP): `S = {e, −e, 0}`, `h(e) = (1 + 2i)/3`, `h(−e) = (1 − 2i)/3`, `h(0) = 1/5`,
  numerators `c(e) = 5 + 10i`, `c(−e) = 5 − 10i`, `c(0) = 3` over `D = 15`; `H^k δ_y` as a walk in the coordinate
  (`walk3`). Sites `x = e`, `y ∈ {0, −e}`; depths `(p, q) = (1, 2)` and `(2, 1)`, and `p = 0`, `q = 0`.
* Bites of SPLIT-T and SPLIT-G: the shift `h(e) = 1`, `h(−e) = 0` on `{e, −e}` (`S = −S` holds, the conjugation
  fails); `h = 1` on the one-directional `{e}` (the conjugation holds, `S = −S` fails); the non-real `h(e)` (the
  conjugation dropped or moved); the reach `R_0` in place of `R_1` and the reach centred at `y`; the depth `p + q +
  1`; `δ_y` in place of `δ_x`. The same for the numerators.
* `d = 0`, `S = {0}`, `h(0) = r` real (`r = 1, 1/2, 2`) and `h(0) = −i`: the explicit solutions `e^{i h(0) t} δ_0`.
  There RES-M's radius is FRG-T's (`moment_rhs_dim0`). Bites of every hypothesis and part of RES-M: the Hermitian
  hypothesis (`e − 2 > 1/2`), the solution notion (constant curve, zero curve), the constant `1` (it cannot be
  `99/100`: `bite_moment_constant`), the Taylor order, the exponent, the factorial and both norms.
* The regime where RES-M beats FRG-T and the trivial bound: the `d = 1` data at `t = 1/4`, radius `259/7200` against
  FRG-T's (proved) `((2√5/3 + 1/5)/4)²/2 > 1/12` (`moment_beats_taylor`); and `S = ∅`, radius `0`.
* Form B: SPLIT-T at `q = 0` (`walk_q_zero`), the symmetry `(H^k δ_y)(x) = conj((H^k δ_x)(y))` (`walk_symm`) and the
  diagonal `(H^{2k} δ_y)(y) = ‖H^k δ_y‖²` (`walk_diag`; `259/225` on the data); SPLIT-G on the diagonal (a nonnegative
  integer); SPLIT-G with the proved PROP-R, the order-2 Taylor polynomial from half-depth walks (`gauss_taylor_two`;
  `p_2(0) = 1 + i/20 − 259/7200` on the data); RES-M with the proved FRG-E on the `d = 1` data (`Re u(1/4, e) < 0`),
  and with the proved PROP-P on the same solution (`|u(1/4, e)|² ∈ [1/50, 1/20]` inside PROP-P's `[1/200, 1/10]`), at
  one site (FRG-T's radius, attained to within 1%), for `S = ∅` (exact); SPLIT-T with RES-M on the diagonal (the
  radius is the size of the next Taylor term).
* What this layer cannot see: at `p = 0` SPLIT-T and SPLIT-G are tautologies; a reach set larger than `R_p(x)` (for
  example `R_{p+q}(x)`) changes nothing, since `H^p δ_x` vanishes outside `R_p(x)` (plant record T-h); the roles of
  `N` and `M` in RES-M can be exchanged (plant record M-i); `(N+M+1)!` in place of `(N+M+2)!` is a true weakening
  (plant record M-c).
-/

namespace OscInt.API.SplitTaylorSanity

open OscInt.Statements OscInt.API.LatticeGroupSanity OscInt.API.FiniteRangeSanity
  OscInt.API.FiniteRangePropagationSanity

/-- `H^0 δ_y = δ_y` (every `d`, `S`, `h`, `y`). -/
theorem iterate_zero_delta (d : ℕ) (S : Finset (Fin d → ℤ)) (h : (Fin d → ℤ) → ℂ) (y : Fin d → ℤ) :
    (hopApply d S h)^[0] (siteDelta d y) = siteDelta d y := rfl

/-- `R_0(x) = {x}`. -/
theorem hopReach_zero (d : ℕ) (S : Finset (Fin d → ℤ)) (x : Fin d → ℤ) : hopReach d S x 0 = {x} := rfl

/-- `R_1(x) = {x} ∪ (x + S)`. -/
theorem hopReach_one (d : ℕ) (S : Finset (Fin d → ℤ)) (x : Fin d → ℤ) :
    hopReach d S x 1 = {x} ∪ Finset.image₂ (· + ·) {x} S := rfl

/-- `R_1(0) = {e, −e, 0}` for the `d = 1` Hermitian stencil. -/
theorem hopReach_herm1_zero : hopReach 1 hermS1 0 1 = hermS1 := by decide

/-- `R_1(e) = {e, 2e, 0}` for the stencil `{e, −e, 0}`. -/
theorem hopReach_herm1_e : hopReach 1 hermS1 (latticeUnit 1 0) 1 = {latticeUnit 1 0, ![2], 0} := by decide

/-- `R_2(e) = {−e, 0, e, 2e, 3e}` for the stencil `{e, −e, 0}`. -/
theorem hopReach_herm1_e_two :
    hopReach 1 hermS1 (latticeUnit 1 0) 2 = {-latticeUnit 1 0, 0, latticeUnit 1 0, ![2], ![3]} := by decide

/-- `R_1(e) = {e, 2e, 0}` for `{e, −e}`. -/
theorem hopReach_pm_e : hopReach 1 pmS (latticeUnit 1 0) 1 = {latticeUnit 1 0, ![2], 0} := by decide

/-- `R_1(e) = {e, 2e}` for the one-directional `{e}` (`0 ∉ R_1(e)`). -/
theorem hopReach_one_e : hopReach 1 oneS (latticeUnit 1 0) 1 = {latticeUnit 1 0, ![2]} := by decide

/-- The coordinate form of `δ_y` on `ℤ¹`. -/
theorem siteDelta_coord (y w : Fin 1 → ℤ) : siteDelta 1 y w = if w 0 = y 0 then 1 else 0 :=
  if_congr ⟨fun h => by rw [h], fun h => fin1_ext h⟩ rfl rfl

/-- `H^k δ_y` for a hopping on (a subset of) `{e, −e, 0}` with values `a = h(e)`, `b = h(−e)`, `c = h(0)`, as a
function of the coordinate: `w_0 = δ_y`, `w_{k+1}(n) = a w_k(n − 1) + b w_k(n + 1) + c w_k(n)`. -/
def walk3 (a b c : ℂ) (y : ℤ) : ℕ → ℤ → ℂ
  | 0 => fun n => if n = y then 1 else 0
  | k + 1 => fun n => a * walk3 a b c y k (n - 1) + b * walk3 a b c y k (n + 1) + c * walk3 a b c y k n

/-- On `{e, −e, 0}`: `H g(x) = h(e) g(x − e) + h(−e) g(x + e) + h(0) g(x)`, every `h`, for `g` a function `φ` of the
coordinate. -/
theorem hopApply_herm3 (h g : (Fin 1 → ℤ) → ℂ) (φ : ℤ → ℂ) (hg : ∀ y, g y = φ (y 0)) (x : Fin 1 → ℤ) :
    hopApply 1 hermS1 h g x =
      h (latticeUnit 1 0) * φ (x 0 - 1) + h (-latticeUnit 1 0) * φ (x 0 + 1) + h 0 * φ (x 0) := by
  have hn1 : latticeUnit 1 0 ∉ ({-latticeUnit 1 0, 0} : Finset (Fin 1 → ℤ)) := by
    simp [e1_ne_neg, latticeUnit_ne_zero]
  have hn2 : -latticeUnit 1 0 ∉ ({0} : Finset (Fin 1 → ℤ)) := by simp [latticeUnit_ne_zero]
  rw [hopApply, hermS1, Finset.sum_insert hn1, Finset.sum_insert hn2, Finset.sum_singleton, hg, hg, hg]
  simp [latticeUnit_self, add_assoc]

/-- On `{e, −e, 0}`: `H^k δ_y` is `walk3` (every `h`). -/
theorem iterate_herm3 (h : (Fin 1 → ℤ) → ℂ) (y : Fin 1 → ℤ) (k : ℕ) (w : Fin 1 → ℤ) :
    (hopApply 1 hermS1 h)^[k] (siteDelta 1 y) w =
      walk3 (h (latticeUnit 1 0)) (h (-latticeUnit 1 0)) (h 0) (y 0) k (w 0) := by
  induction k generalizing w with
  | zero => exact siteDelta_coord y w
  | succ k ih =>
    rw [Function.iterate_succ_apply', hopApply_herm3 _ _ _ ih]
    rfl

/-- On `{e, −e}`: `H^k δ_y` is `walk3` with `c = 0` (every `h`). -/
theorem iterate_pm2 (h : (Fin 1 → ℤ) → ℂ) (y : Fin 1 → ℤ) (k : ℕ) (w : Fin 1 → ℤ) :
    (hopApply 1 pmS h)^[k] (siteDelta 1 y) w =
      walk3 (h (latticeUnit 1 0)) (h (-latticeUnit 1 0)) 0 (y 0) k (w 0) := by
  induction k generalizing w with
  | zero => exact siteDelta_coord y w
  | succ k ih =>
    rw [Function.iterate_succ_apply', hopApply]
    simp only [ih]
    rw [pmS, Finset.sum_pair e1_ne_neg]
    simp [walk3, latticeUnit_self]

/-- On the one-directional `{e}`: `H^k δ_y` is `walk3` with `b = c = 0` (every `h`). -/
theorem iterate_one1 (h : (Fin 1 → ℤ) → ℂ) (y : Fin 1 → ℤ) (k : ℕ) (w : Fin 1 → ℤ) :
    (hopApply 1 oneS h)^[k] (siteDelta 1 y) w = walk3 (h (latticeUnit 1 0)) 0 0 (y 0) k (w 0) := by
  induction k generalizing w with
  | zero => exact siteDelta_coord y w
  | succ k ih =>
    rw [Function.iterate_succ_apply', hopApply]
    simp only [ih]
    rw [oneS, Finset.sum_singleton]
    simp [walk3, latticeUnit_self]

/-- The `d = 1` Hermitian data in `walk3` form: `a = (1 + 2i)/3`, `b = (1 − 2i)/3`, `c = 1/5`. -/
theorem iterate_herm1 (y : Fin 1 → ℤ) (k : ℕ) (w : Fin 1 → ℤ) :
    (hopApply 1 hermS1 hermH1)^[k] (siteDelta 1 y) w =
      walk3 ((1 + 2 * Complex.I) / 3) ((1 - 2 * Complex.I) / 3) (1 / 5) (y 0) k (w 0) := by
  rw [iterate_herm3, hermH1_e, hermH1_neg_e, hermH1_zero]

/-- **One application** on the `d = 1` Hermitian data: `H δ_{−e}` is `h(e)` at `0`, `h(0)` at `−e`, `h(−e)` at `−2e`
and `0` at `e`. -/
theorem herm1_one_step :
    (hopApply 1 hermS1 hermH1)^[1] (siteDelta 1 (-latticeUnit 1 0)) 0 = (1 + 2 * Complex.I) / 3 ∧
      (hopApply 1 hermS1 hermH1)^[1] (siteDelta 1 (-latticeUnit 1 0)) (-latticeUnit 1 0) = 1 / 5 ∧
      (hopApply 1 hermS1 hermH1)^[1] (siteDelta 1 (-latticeUnit 1 0)) ![-2] = (1 - 2 * Complex.I) / 3 ∧
      (hopApply 1 hermS1 hermH1)^[1] (siteDelta 1 (-latticeUnit 1 0)) (latticeUnit 1 0) = 0 := by
  simp only [iterate_herm1]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [walk3, latticeUnit_self]

/-- **Two applications** on the `d = 1` Hermitian data: `(H²δ_0)(0) = 2|h(e)|² + h(0)² = 259/225`,
`(H²δ_0)(e) = 2 h(0) h(e) = (2 + 4i)/15`, `(H²δ_0)(2e) = h(e)² = (−3 + 4i)/9`, `(H²δ_0)(3e) = 0`. -/
theorem herm1_two_steps :
    (hopApply 1 hermS1 hermH1)^[2] (siteDelta 1 0) 0 = 259 / 225 ∧
      (hopApply 1 hermS1 hermH1)^[2] (siteDelta 1 0) (latticeUnit 1 0) = (2 + 4 * Complex.I) / 15 ∧
      (hopApply 1 hermS1 hermH1)^[2] (siteDelta 1 0) ![2] = (-3 + 4 * Complex.I) / 9 ∧
      (hopApply 1 hermS1 hermH1)^[2] (siteDelta 1 0) ![3] = 0 := by
  simp only [iterate_herm1]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [walk3, latticeUnit_self] <;> ring_nf <;> rw [Complex.I_sq] <;> ring

/-- **SPLIT-T, the right-hand side at `p = 0`** (`d = 1` Hermitian data, `x = e`, `y = −e`, `q = 2`): the sum over
`R_0(e) = {e}` is the left-hand side `(H²δ_{−e})(e) = h(e)² = (−3 + 4i)/9`. -/
theorem walk_rhs_p_zero :
    ∑ s ∈ hopReach 1 hermS1 (latticeUnit 1 0) 0,
        (starRingEnd ℂ) ((hopApply 1 hermS1 hermH1)^[0] (siteDelta 1 (latticeUnit 1 0)) s) *
          (hopApply 1 hermS1 hermH1)^[2] (siteDelta 1 (-latticeUnit 1 0)) s = (-3 + 4 * Complex.I) / 9 ∧
      (hopApply 1 hermS1 hermH1)^[0 + 2] (siteDelta 1 (-latticeUnit 1 0)) (latticeUnit 1 0) =
        (-3 + 4 * Complex.I) / 9 := by
  rw [hopReach_zero, Finset.sum_singleton]
  simp only [iterate_herm1]
  constructor <;> norm_num [walk3, latticeUnit_self] <;> ring_nf <;> rw [Complex.I_sq] <;> ring

/-- **SPLIT-T, the right-hand side at `q = 0`** (`d = 1` Hermitian data, `x = e`, `y = 0`, `p = 1`): the sum over
`R_1(e) = {e, 2e, 0}` is `conj((H δ_e)(0)) = conj h(−e) = (1 + 2i)/3 = h(e) = (H δ_0)(e)`. -/
theorem walk_rhs_q_zero :
    ∑ s ∈ hopReach 1 hermS1 (latticeUnit 1 0) 1,
        (starRingEnd ℂ) ((hopApply 1 hermS1 hermH1)^[1] (siteDelta 1 (latticeUnit 1 0)) s) *
          (hopApply 1 hermS1 hermH1)^[0] (siteDelta 1 0) s = (1 + 2 * Complex.I) / 3 ∧
      (hopApply 1 hermS1 hermH1)^[1 + 0] (siteDelta 1 0) (latticeUnit 1 0) = (1 + 2 * Complex.I) / 3 := by
  rw [hopReach_herm1_e, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [iterate_herm1]
  constructor <;> norm_num [walk3, latticeUnit_self, Complex.conj_I, map_div₀, map_ofNat]

/-- **SPLIT-T on closed data, `p < q`** (`d = 1` Hermitian data, `x = e`, `y = −e`, `p = 1`, `q = 2`): both sides are
`3 h(0) h(e)² = (−3 + 4i)/15`. -/
theorem walk_instance_one_two :
    (hopApply 1 hermS1 hermH1)^[1 + 2] (siteDelta 1 (-latticeUnit 1 0)) (latticeUnit 1 0) =
        (-3 + 4 * Complex.I) / 15 ∧
      ∑ s ∈ hopReach 1 hermS1 (latticeUnit 1 0) 1,
        (starRingEnd ℂ) ((hopApply 1 hermS1 hermH1)^[1] (siteDelta 1 (latticeUnit 1 0)) s) *
          (hopApply 1 hermS1 hermH1)^[2] (siteDelta 1 (-latticeUnit 1 0)) s = (-3 + 4 * Complex.I) / 15 := by
  rw [hopReach_herm1_e, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [iterate_herm1]
  constructor <;> simp [walk3, latticeUnit_self, Complex.conj_I, map_div₀, map_ofNat] <;> ring_nf <;>
    rw [Complex.I_sq] <;> ring

/-- **SPLIT-T on closed data, `p > q`** (`d = 1` Hermitian data, `x = e`, `y = −e`, `p = 2`, `q = 1`): the sum over
`R_2(e) = {−e, 0, e, 2e, 3e}` is again `(−3 + 4i)/15`. -/
theorem walk_instance_two_one :
    ∑ s ∈ hopReach 1 hermS1 (latticeUnit 1 0) 2,
        (starRingEnd ℂ) ((hopApply 1 hermS1 hermH1)^[2] (siteDelta 1 (latticeUnit 1 0)) s) *
          (hopApply 1 hermS1 hermH1)^[1] (siteDelta 1 (-latticeUnit 1 0)) s = (-3 + 4 * Complex.I) / 15 := by
  rw [hopReach_herm1_e_two, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [iterate_herm1]
  simp [walk3, latticeUnit_self, Complex.conj_I, map_div₀, map_ofNat]
  ring_nf
  rw [Complex.I_sq]
  ring

/-- The shift hopping on `{e, −e}`: `h(e) = 1`, `h(−e) = 0`. -/
noncomputable def shiftH (z : Fin 1 → ℤ) : ℂ := if z = latticeUnit 1 0 then 1 else 0

/-- **Bite of `IsHermitianHopping` in SPLIT-T** (its conjugation half): the shift `h(e) = 1`, `h(−e) = 0` on `S = {e,
−e}` (so `S = −S`) is not Hermitian, and at `p = 1`, `q = 0`, `x = e`, `y = 0` the left side is `(H δ_0)(e) = 1`, the
right side `conj((H δ_e)(0)) = conj h(−e) = 0`. -/
theorem bite_walk_hermitian :
    (∀ z ∈ pmS, -z ∈ pmS) ∧ ¬ IsHermitianHopping 1 pmS shiftH ∧
      (hopApply 1 pmS shiftH)^[1 + 0] (siteDelta 1 0) (latticeUnit 1 0) = 1 ∧
      ∑ s ∈ hopReach 1 pmS (latticeUnit 1 0) 1,
        (starRingEnd ℂ) ((hopApply 1 pmS shiftH)^[1] (siteDelta 1 (latticeUnit 1 0)) s) *
          (hopApply 1 pmS shiftH)^[0] (siteDelta 1 0) s = 0 := by
  have h1 : shiftH (latticeUnit 1 0) = 1 := by simp [shiftH]
  have h2 : shiftH (-latticeUnit 1 0) = 0 := by simp [shiftH, e1_ne_neg.symm]
  refine ⟨by decide, fun h => ?_, ?_, ?_⟩
  · have := (h (latticeUnit 1 0) (by simp [pmS])).2
    rw [h1, h2, map_one] at this
    exact zero_ne_one this
  · rw [iterate_pm2, h1, h2]
    norm_num [walk3, latticeUnit_self]
  · rw [hopReach_pm_e, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [iterate_pm2, h1, h2]
    norm_num [walk3, latticeUnit_self]

/-- **Bite of `IsHermitianHopping` in SPLIT-T** (its half `S = −S`): on the one-directional `S = {e}` with `h = 1` the
conjugation half holds and `S = −S` fails; at `p = 1`, `q = 0`, `x = e`, `y = 0` the left side is `1`, the right side
`0` (`0 ∉ R_1(e)`). -/
theorem bite_walk_hermitian_set :
    (∀ z ∈ oneS, (fun _ => (1 : ℂ)) (-z) = (starRingEnd ℂ) ((fun _ => (1 : ℂ)) z)) ∧
      ¬ IsHermitianHopping 1 oneS (fun _ => 1) ∧
      (hopApply 1 oneS (fun _ => 1))^[1 + 0] (siteDelta 1 0) (latticeUnit 1 0) = 1 ∧
      ∑ s ∈ hopReach 1 oneS (latticeUnit 1 0) 1,
        (starRingEnd ℂ) ((hopApply 1 oneS (fun _ => 1))^[1] (siteDelta 1 (latticeUnit 1 0)) s) *
          (hopApply 1 oneS (fun _ => 1))^[0] (siteDelta 1 0) s = 0 := by
  refine ⟨fun _ _ => by simp, fun h => ?_, ?_, ?_⟩
  · have := (h (latticeUnit 1 0) (by simp [oneS])).1
    simp only [oneS, Finset.mem_singleton] at this
    exact e1_ne_neg this.symm
  · rw [iterate_one1]
    norm_num [walk3, latticeUnit_self]
  · rw [hopReach_one_e, Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [iterate_one1]
    norm_num [walk3, latticeUnit_self]

/-- **Bite of the conjugation in SPLIT-T** (`d = 1` Hermitian data, non-real `h(e)`, `p = 1`, `q = 0`, `x = e`, `y =
0`): without it, or with it on the second factor, the sum over `R_1(e)` is `h(−e) = (1 − 2i)/3`, not `(H δ_0)(e) =
h(e) = (1 + 2i)/3`. -/
theorem bite_walk_conj :
    ∑ s ∈ hopReach 1 hermS1 (latticeUnit 1 0) 1,
        (hopApply 1 hermS1 hermH1)^[1] (siteDelta 1 (latticeUnit 1 0)) s *
          (hopApply 1 hermS1 hermH1)^[0] (siteDelta 1 0) s = (1 - 2 * Complex.I) / 3 ∧
      ∑ s ∈ hopReach 1 hermS1 (latticeUnit 1 0) 1,
        (hopApply 1 hermS1 hermH1)^[1] (siteDelta 1 (latticeUnit 1 0)) s *
          (starRingEnd ℂ) ((hopApply 1 hermS1 hermH1)^[0] (siteDelta 1 0) s) = (1 - 2 * Complex.I) / 3 ∧
      (1 - 2 * Complex.I) / 3 ≠ (1 + 2 * Complex.I) / 3 := by
  rw [hopReach_herm1_e, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [iterate_herm1]
  refine ⟨by norm_num [walk3, latticeUnit_self], by norm_num [walk3, latticeUnit_self], fun h => ?_⟩
  have := congrArg Complex.im h
  simp at this
  norm_num at this

/-- **Bite of the reach set in SPLIT-T**: at `p = 1`, `q = 0`, `x = e`, `y = 0` the sum over `R_0(e) = {e}` (one hop
too few) is `0 ≠ h(e)`; at `p = 0`, `q = 1` the sum over `R_0(0)` (centred at `y`, not at `x`) is `0 ≠ h(e)`. -/
theorem bite_walk_reach :
    ∑ s ∈ hopReach 1 hermS1 (latticeUnit 1 0) 0,
        (starRingEnd ℂ) ((hopApply 1 hermS1 hermH1)^[1] (siteDelta 1 (latticeUnit 1 0)) s) *
          (hopApply 1 hermS1 hermH1)^[0] (siteDelta 1 0) s = 0 ∧
      ∑ s ∈ hopReach 1 hermS1 0 0,
        (starRingEnd ℂ) ((hopApply 1 hermS1 hermH1)^[0] (siteDelta 1 (latticeUnit 1 0)) s) *
          (hopApply 1 hermS1 hermH1)^[1] (siteDelta 1 0) s = 0 ∧
      (hopApply 1 hermS1 hermH1)^[0 + 1] (siteDelta 1 0) (latticeUnit 1 0) = (1 + 2 * Complex.I) / 3 ∧
      (1 + 2 * Complex.I) / 3 ≠ 0 := by
  rw [hopReach_zero, hopReach_zero, Finset.sum_singleton, Finset.sum_singleton]
  simp only [iterate_herm1]
  refine ⟨by norm_num [walk3, latticeUnit_self], by norm_num [walk3, latticeUnit_self],
    by norm_num [walk3, latticeUnit_self], fun h => ?_⟩
  have := congrArg Complex.im h
  simp at this

/-- **Bite of the depth `p + q` and of the source `δ_x` in SPLIT-T** (`d = 1` Hermitian data): at `p = q = 0`, `x = y
= 0` the right side is `1`, while `(H^{0+0+1} δ_0)(0) = h(0) = 1/5`; at `p = 1`, `q = 0`, `x = e`, `y = 0` the sum
with `δ_y` in place of `δ_x` in the first factor is `conj h(0) = 1/5 ≠ h(e)`. -/
theorem bite_walk_depth_source :
    ∑ s ∈ hopReach 1 hermS1 0 0,
        (starRingEnd ℂ) ((hopApply 1 hermS1 hermH1)^[0] (siteDelta 1 0) s) *
          (hopApply 1 hermS1 hermH1)^[0] (siteDelta 1 0) s = 1 ∧
      (hopApply 1 hermS1 hermH1)^[0 + 0 + 1] (siteDelta 1 0) 0 = 1 / 5 ∧
      ∑ s ∈ hopReach 1 hermS1 (latticeUnit 1 0) 1,
        (starRingEnd ℂ) ((hopApply 1 hermS1 hermH1)^[1] (siteDelta 1 0) s) *
          (hopApply 1 hermS1 hermH1)^[0] (siteDelta 1 0) s = 1 / 5 := by
  rw [hopReach_zero, Finset.sum_singleton, hopReach_herm1_e, Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [iterate_herm1]
  refine ⟨by norm_num [walk3], by norm_num [walk3], ?_⟩
  norm_num [walk3, latticeUnit_self, map_div₀, map_ofNat]

/-! ### SPLIT-G: walk numerators on closed data -/

/-- The numerators `c(e) = 5 + 10i`, `c(−e) = 5 − 10i`, `c(0) = 3` (batch PRP) satisfy SPLIT-G's hypothesis. -/
theorem herm1C_hermitian : ∀ z ∈ hermS1, -z ∈ hermS1 ∧ herm1C (-z) = star (herm1C z) := by decide

/-- **Walk numerators at depth 0, 1, 2** of the `d = 1` data: `W_0 = δ_0`; `W_1 = c` (`W_1(2e) = 0`);
`W_2(0) = 2|c(e)|² + c(0)² = 259`, `W_2(e) = 2c(0)c(e) = 30 + 60i`, `W_2(2e) = c(e)² = −75 + 100i`,
`W_2(−2e) = c(−e)² = −75 − 100i`, `W_2(3e) = 0`. -/
theorem gauss_herm1_values :
    gaussWalk 1 hermS1 herm1C 0 0 0 = 1 ∧ gaussWalk 1 hermS1 herm1C 0 0 (latticeUnit 1 0) = 0 ∧
      gaussWalk 1 hermS1 herm1C 0 1 (latticeUnit 1 0) = ⟨5, 10⟩ ∧
      gaussWalk 1 hermS1 herm1C 0 1 (-latticeUnit 1 0) = ⟨5, -10⟩ ∧
      gaussWalk 1 hermS1 herm1C 0 1 0 = ⟨3, 0⟩ ∧ gaussWalk 1 hermS1 herm1C 0 1 ![2] = 0 ∧
      gaussWalk 1 hermS1 herm1C 0 2 0 = ⟨259, 0⟩ ∧ gaussWalk 1 hermS1 herm1C 0 2 (latticeUnit 1 0) = ⟨30, 60⟩ ∧
      gaussWalk 1 hermS1 herm1C 0 2 ![2] = ⟨-75, 100⟩ ∧ gaussWalk 1 hermS1 herm1C 0 2 ![-2] = ⟨-75, -100⟩ ∧
      gaussWalk 1 hermS1 herm1C 0 2 ![3] = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-- **SPLIT-G on closed data** (`d = 1` numerators): at `p = q = 1`, `x = y = 0`,
`W_2(0) = Σ_{s ∈ R_1(0)} |W_1(s)|² = 125 + 125 + 9 = 259`; at `p = q = 1`, `x = e`, `y = −e`,
`W^{(−e)}_2(e) = conj(W^{(e)}_1(0)) W^{(−e)}_1(0) = c(e)² = −75 + 100i`; at `p = 2`, `q = 0`, `x = e`, `y = −e`,
`W^{(−e)}_2(e) = conj(W^{(e)}_2(−e))`. -/
theorem gauss_instances :
    gaussWalk 1 hermS1 herm1C 0 (1 + 1) 0 =
        ∑ s ∈ hopReach 1 hermS1 0 1, star (gaussWalk 1 hermS1 herm1C 0 1 s) * gaussWalk 1 hermS1 herm1C 0 1 s ∧
      gaussWalk 1 hermS1 herm1C (-latticeUnit 1 0) (1 + 1) (latticeUnit 1 0) =
        ∑ s ∈ hopReach 1 hermS1 (latticeUnit 1 0) 1,
          star (gaussWalk 1 hermS1 herm1C (latticeUnit 1 0) 1 s) *
            gaussWalk 1 hermS1 herm1C (-latticeUnit 1 0) 1 s ∧
      gaussWalk 1 hermS1 herm1C (-latticeUnit 1 0) (2 + 0) (latticeUnit 1 0) =
        ∑ s ∈ hopReach 1 hermS1 (latticeUnit 1 0) 2,
          star (gaussWalk 1 hermS1 herm1C (latticeUnit 1 0) 2 s) *
            gaussWalk 1 hermS1 herm1C (-latticeUnit 1 0) 0 s ∧
      gaussWalk 1 hermS1 herm1C (-latticeUnit 1 0) (1 + 1) (latticeUnit 1 0) = ⟨-75, 100⟩ := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

/-- **SPLIT-G, the right-hand sides at `p = 0` and `q = 0`** (`d = 1` numerators, `x = e`, `y = 0`): at `p = 0`, `q =
2` the sum over `R_0(e)` is `W_2(e) = 30 + 60i`; at `p = 1`, `q = 0` it is `conj(W^{(e)}_1(0)) = conj c(−e) = c(e)`.
-/
theorem gauss_rhs_p_q_zero :
    ∑ s ∈ hopReach 1 hermS1 (latticeUnit 1 0) 0,
        star (gaussWalk 1 hermS1 herm1C (latticeUnit 1 0) 0 s) * gaussWalk 1 hermS1 herm1C 0 2 s = ⟨30, 60⟩ ∧
      ∑ s ∈ hopReach 1 hermS1 (latticeUnit 1 0) 1,
        star (gaussWalk 1 hermS1 herm1C (latticeUnit 1 0) 1 s) * gaussWalk 1 hermS1 herm1C 0 0 s = ⟨5, 10⟩ := by
  constructor <;> decide

/-- The shift numerators on `{e, −e}`: `c(e) = 1`, `c(−e) = 0`. -/
def shiftC (z : Fin 1 → ℤ) : GaussianInt := if z = latticeUnit 1 0 then 1 else 0

/-- **Bite of SPLIT-G's hypothesis** (its conjugation half): the shift numerators on `S = {e, −e}` have `S = −S` but
`c(−e) ≠ conj c(e)`, and at `p = 1`, `q = 0`, `x = e`, `y = 0`: `W_1(e) = 1`, the sum is `0`. -/
theorem bite_gauss_hermitian :
    (∀ z ∈ pmS, -z ∈ pmS) ∧ ¬ (∀ z ∈ pmS, -z ∈ pmS ∧ shiftC (-z) = star (shiftC z)) ∧
      gaussWalk 1 pmS shiftC 0 (1 + 0) (latticeUnit 1 0) = 1 ∧
      ∑ s ∈ hopReach 1 pmS (latticeUnit 1 0) 1,
        star (gaussWalk 1 pmS shiftC (latticeUnit 1 0) 1 s) * gaussWalk 1 pmS shiftC 0 0 s = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

/-- **Bite of SPLIT-G's hypothesis** (its half `S = −S`): `S = {e}`, `c = 1` satisfies `c(−z) = conj c(z)` on `S`, not
`−z ∈ S`; at `p = 1`, `q = 0`, `x = e`, `y = 0`: `W_1(e) = 1`, the sum is `0`. -/
theorem bite_gauss_hermitian_set :
    (∀ z ∈ oneS, (fun _ => (1 : GaussianInt)) (-z) = star ((fun _ => (1 : GaussianInt)) z)) ∧
      ¬ (∀ z ∈ oneS, -z ∈ oneS ∧ (fun _ => (1 : GaussianInt)) (-z) = star ((fun _ => (1 : GaussianInt)) z)) ∧
      gaussWalk 1 oneS (fun _ => 1) 0 (1 + 0) (latticeUnit 1 0) = 1 ∧
      ∑ s ∈ hopReach 1 oneS (latticeUnit 1 0) 1,
        star (gaussWalk 1 oneS (fun _ => 1) (latticeUnit 1 0) 1 s) * gaussWalk 1 oneS (fun _ => 1) 0 0 s = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

/-- **Bite of the conjugation and of the reach set in SPLIT-G** (`d = 1` numerators, `p = 1`, `q = 0`, `x = e`, `y =
0`): `W_1(e) = 5 + 10i`; without `star`, or with it on the second factor, the sum is `c(−e) = 5 − 10i`; over `R_0(e)`
it is `0`. -/
theorem bite_gauss_star_reach :
    gaussWalk 1 hermS1 herm1C 0 (1 + 0) (latticeUnit 1 0) = ⟨5, 10⟩ ∧
      ∑ s ∈ hopReach 1 hermS1 (latticeUnit 1 0) 1,
        gaussWalk 1 hermS1 herm1C (latticeUnit 1 0) 1 s * gaussWalk 1 hermS1 herm1C 0 0 s = ⟨5, -10⟩ ∧
      ∑ s ∈ hopReach 1 hermS1 (latticeUnit 1 0) 1,
        gaussWalk 1 hermS1 herm1C (latticeUnit 1 0) 1 s * star (gaussWalk 1 hermS1 herm1C 0 0 s) = ⟨5, -10⟩ ∧
      ∑ s ∈ hopReach 1 hermS1 (latticeUnit 1 0) 0,
        star (gaussWalk 1 hermS1 herm1C (latticeUnit 1 0) 1 s) * gaussWalk 1 hermS1 herm1C 0 0 s = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

/-! ### RES-M on closed data -/

/-- At `d = 0` every reach set is `{y}` (one site). -/
theorem hopReach_dim0 (S : Finset (Fin 0 → ℤ)) (y : Fin 0 → ℤ) (N : ℕ) : hopReach 0 S y N = {y} :=
  Finset.eq_singleton_iff_unique_mem.2 ⟨mem_hopReach_self 0 S y N, fun z _ => Subsingleton.elim z y⟩

/-- `d = 0`, `S = {0}`: `H^k g = h(0)^k g`. -/
theorem iterate_dim0 (h g : (Fin 0 → ℤ) → ℂ) (k : ℕ) (x : Fin 0 → ℤ) :
    (hopApply 0 {0} h)^[k] g x = h 0 ^ k * g x := by
  induction k generalizing x with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', hopApply_dim0, ih, pow_succ]; ring

/-- `d = 0`, `S = {0}`: the walk norm `√(Σ_{s ∈ R_k(0)} |(H^k δ_0)(s)|²)` is `|h(0)|^k`. -/
theorem walkNorm_dim0 (h : (Fin 0 → ℤ) → ℂ) (k : ℕ) :
    Real.sqrt (∑ s ∈ hopReach 0 {0} 0 k, ‖(hopApply 0 {0} h)^[k] (siteDelta 0 0) s‖ ^ 2) = ‖h 0‖ ^ k := by
  rw [hopReach_dim0, Finset.sum_singleton, iterate_dim0, siteDelta_self, mul_one, norm_pow,
    Real.sqrt_sq (pow_nonneg (norm_nonneg _) _)]

/-- **RES-M's right-hand side at `d = 0`**, `S = {0}`: `|t|^{K+1}/(K+1)! · |h(0)|^{N+1} · |h(0)|^{M+1}`, `K = N + M +
1`, which is FRG-T's radius `r_K` for the mass `|h(0)|` (one site: `‖H^n δ‖ = M^n`, so the two bounds agree there). -/
theorem moment_rhs_dim0 (h : (Fin 0 → ℤ) → ℂ) (t : ℝ) (N M : ℕ) :
    |t| ^ (N + M + 2) / ((N + M + 2).factorial : ℝ) *
        Real.sqrt (∑ s ∈ hopReach 0 {0} 0 (N + 1), ‖(hopApply 0 {0} h)^[N + 1] (siteDelta 0 0) s‖ ^ 2) *
        Real.sqrt (∑ s ∈ hopReach 0 {0} 0 (M + 1), ‖(hopApply 0 {0} h)^[M + 1] (siteDelta 0 0) s‖ ^ 2) =
      hopRadius (hopMass 0 {0} h) t (N + M + 1) := by
  rw [walkNorm_dim0, walkNorm_dim0, hopRadius, hopMass, Finset.sum_singleton, mul_pow]
  ring

/-- The explicit one-site solution with datum `δ_0` (batch PRP's `expSol`): `u(t, x) = e^{i h(0) t}`. -/
theorem expSol_single (h : (Fin 0 → ℤ) → ℂ) (t : ℝ) (x : Fin 0 → ℤ) :
    (expSol h (lp.single 2 0 1) t : (Fin 0 → ℤ) → ℂ) x = Complex.exp (Complex.I * h 0 * t) := by
  rw [expSol_apply, Subsingleton.elim x 0, single_apply_self, mul_one]

/-- `d = 0`, real `h(0) = r`, datum `δ_0`: `u(t, x) − p_1(x) = e^{irt} − (1 + irt)`. -/
theorem moment_lhs_dim0 (r t : ℝ) (x : Fin 0 → ℤ) :
    ‖(expSol (fun _ => (r : ℂ)) (lp.single 2 0 1) t : (Fin 0 → ℤ) → ℂ) x -
        hopTaylor 0 {0} (fun _ => (r : ℂ)) (siteDelta 0 0) t (0 + 0 + 1) x‖ =
      ‖Complex.exp ((r * t : ℝ) * Complex.I) - (1 + (r * t : ℝ) * Complex.I)‖ := by
  rw [expSol_single, hopTaylor_dim0_one, Subsingleton.elim x 0, siteDelta_self]
  congr 1
  push_cast
  ring_nf

/-- `‖e^{iθ} − (1 + iθ)‖ ≥ 1 − cos θ ≥ θ²/2 − (5/96) θ⁴` for `|θ| ≤ 1` (`Real.cos_bound`). -/
theorem exp_taylor_one_lower (θ : ℝ) (hθ : |θ| ≤ 1) :
    θ ^ 2 / 2 - θ ^ 4 * (5 / 96) ≤ ‖Complex.exp (θ * Complex.I) - (1 + θ * Complex.I)‖ := by
  have hre : (Complex.exp (θ * Complex.I) - (1 + θ * Complex.I)).re = Real.cos θ - 1 := by
    simp [Complex.exp_ofReal_mul_I_re]
  have hb := Real.cos_bound hθ
  rw [Even.pow_abs ⟨2, rfl⟩ θ] at hb
  have hn := Complex.abs_re_le_norm (Complex.exp (θ * Complex.I) - (1 + θ * Complex.I))
  rw [hre] at hn
  have h1 := (abs_le.mp hb).2
  have h2 := neg_le_abs (Real.cos θ - 1)
  linarith

/-- RES-M's right-hand side at `d = 0`, `h(0) = r`, `N = M = 0`: `t² r²/2`. -/
theorem moment_rhs_dim0_zero (r t : ℝ) :
    |t| ^ (0 + 0 + 2) / ((0 + 0 + 2).factorial : ℝ) *
        Real.sqrt (∑ s ∈ hopReach 0 {0} 0 (0 + 1),
          ‖(hopApply 0 {0} (fun _ => (r : ℂ)))^[0 + 1] (siteDelta 0 0) s‖ ^ 2) *
        Real.sqrt (∑ s ∈ hopReach 0 {0} 0 (0 + 1),
          ‖(hopApply 0 {0} (fun _ => (r : ℂ)))^[0 + 1] (siteDelta 0 0) s‖ ^ 2) = (r * t) ^ 2 / 2 := by
  rw [walkNorm_dim0, Complex.norm_real, Real.norm_eq_abs, mul_assoc,
    show |r| ^ (0 + 1) * |r| ^ (0 + 1) = r ^ 2 by rw [← sq_abs r]; ring,
    show |t| ^ (0 + 0 + 2) = t ^ 2 by rw [← sq_abs t]]
  norm_num [Nat.factorial]
  ring

/-- **Bite of the constant 1 in RES-M** (it cannot be lowered to `99/100`): at `d = 0`, `h(0) = 1`, datum `δ_0`,
`t = 1/10`, `N = M = 0`, the explicit solution has `|u − p_1| ≥ 1/200 − 5/960000 > (99/100) · 1/200`, where `1/200` is
RES-M's right-hand side. -/
theorem bite_moment_constant :
    IsHermitianHopping 0 {0} (fun _ => ((1 : ℝ) : ℂ)) ∧
      IsFiniteRangeSolution 0 {0} (fun _ => ((1 : ℝ) : ℂ)) (lp.single 2 0 1)
        (expSol (fun _ => ((1 : ℝ) : ℂ)) (lp.single 2 0 1)) ∧
      (99 / 100 : ℝ) * (|(1 / 10 : ℝ)| ^ (0 + 0 + 2) / ((0 + 0 + 2).factorial : ℝ) *
          Real.sqrt (∑ s ∈ hopReach 0 {0} 0 (0 + 1),
            ‖(hopApply 0 {0} (fun _ => ((1 : ℝ) : ℂ)))^[0 + 1] (siteDelta 0 0) s‖ ^ 2) *
          Real.sqrt (∑ s ∈ hopReach 0 {0} 0 (0 + 1),
            ‖(hopApply 0 {0} (fun _ => ((1 : ℝ) : ℂ)))^[0 + 1] (siteDelta 0 0) s‖ ^ 2)) <
        ‖(expSol (fun _ => ((1 : ℝ) : ℂ)) (lp.single 2 0 1) (1 / 10) : (Fin 0 → ℤ) → ℂ) 0 -
          hopTaylor 0 {0} (fun _ => ((1 : ℝ) : ℂ)) (siteDelta 0 0) (1 / 10) (0 + 0 + 1) 0‖ := by
  refine ⟨isHermitian_dim0 1, expSol_solution _ _, ?_⟩
  rw [moment_rhs_dim0_zero, moment_lhs_dim0]
  have h := exp_taylor_one_lower (1 * (1 / 10)) (by norm_num [abs_of_pos])
  norm_num at h ⊢
  linarith

/-- **Bite of `IsHermitianHopping` in RES-M**: `d = 0`, `h(0) = −i` (not Hermitian), the explicit solution
`u(t) = e^t δ_0`: at `t = 1`, `N = M = 0`, `|u(1, 0) − p_1(0)| = e − 2 > 1/2`, RES-M's right-hand side. -/
theorem bite_moment_hermitian :
    ¬ IsHermitianHopping 0 {0} (fun _ => -Complex.I) ∧
      IsFiniteRangeSolution 0 {0} (fun _ => -Complex.I) (lp.single 2 0 1)
        (expSol (fun _ => -Complex.I) (lp.single 2 0 1)) ∧
      |(1 : ℝ)| ^ (0 + 0 + 2) / ((0 + 0 + 2).factorial : ℝ) *
          Real.sqrt (∑ s ∈ hopReach 0 {0} 0 (0 + 1),
            ‖(hopApply 0 {0} (fun _ => -Complex.I))^[0 + 1] (siteDelta 0 0) s‖ ^ 2) *
          Real.sqrt (∑ s ∈ hopReach 0 {0} 0 (0 + 1),
            ‖(hopApply 0 {0} (fun _ => -Complex.I))^[0 + 1] (siteDelta 0 0) s‖ ^ 2) <
        ‖(expSol (fun _ => -Complex.I) (lp.single 2 0 1) 1 : (Fin 0 → ℤ) → ℂ) 0 -
          hopTaylor 0 {0} (fun _ => -Complex.I) (siteDelta 0 0) 1 (0 + 0 + 1) 0‖ := by
  refine ⟨not_hermitian_onsite, expSol_solution _ _, ?_⟩
  rw [walkNorm_dim0, expSol_single, hopTaylor_dim0_one, siteDelta_self]
  have e1 : Complex.I * -Complex.I * ((1 : ℝ) : ℂ) = ((1 : ℝ) : ℂ) := by
    rw [mul_neg, Complex.I_mul_I, neg_neg, one_mul]
  have e2 : (1 : ℂ) + Complex.I * ((1 : ℝ) : ℂ) * (-Complex.I * 1) = ((2 : ℝ) : ℂ) := by
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [e1, e2, ← Complex.ofReal_exp, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, norm_neg,
    Complex.norm_I]
  have he := Real.exp_one_gt_d9
  rw [abs_of_pos (show (0 : ℝ) < Real.exp 1 - 2 by norm_num at he; linarith)]
  norm_num
  linarith

/-- **Bite of the solution notion in RES-M** (`d = 0`, `h(0) = 1`): the constant curve `δ_0` is not a solution and
violates RES-M at `t = 1`, `N = M = 0` (`|1 − (1 + i)| = 1 > 1/2`); the zero curve satisfies the derivative clause but
not `u(0) = δ_0`, and violates RES-M at `t = 0` (`|0 − 1| = 1 > 0`). -/
theorem bite_moment_solution :
    ¬ IsFiniteRangeSolution 0 {0} (fun _ => ((1 : ℝ) : ℂ)) (lp.single 2 0 1) (fun _ => lp.single 2 0 1) ∧
      |(1 : ℝ)| ^ (0 + 0 + 2) / ((0 + 0 + 2).factorial : ℝ) *
          Real.sqrt (∑ s ∈ hopReach 0 {0} 0 (0 + 1),
            ‖(hopApply 0 {0} (fun _ => ((1 : ℝ) : ℂ)))^[0 + 1] (siteDelta 0 0) s‖ ^ 2) *
          Real.sqrt (∑ s ∈ hopReach 0 {0} 0 (0 + 1),
            ‖(hopApply 0 {0} (fun _ => ((1 : ℝ) : ℂ)))^[0 + 1] (siteDelta 0 0) s‖ ^ 2) <
        ‖((fun _ => lp.single 2 0 1 : ℝ → LatticeL2 0) 1 : (Fin 0 → ℤ) → ℂ) 0 -
          hopTaylor 0 {0} (fun _ => ((1 : ℝ) : ℂ)) (siteDelta 0 0) 1 (0 + 0 + 1) 0‖ ∧
      ¬ IsFiniteRangeSolution 0 {0} (fun _ => ((1 : ℝ) : ℂ)) (lp.single 2 0 1)
        (expSol (fun _ => ((1 : ℝ) : ℂ)) 0) ∧
      (∀ t : ℝ, ∃ w : LatticeL2 0, HasDerivAt (expSol (fun _ => ((1 : ℝ) : ℂ)) 0) w t ∧
        ∀ x : Fin 0 → ℤ, w x = Complex.I *
          hopApply 0 {0} (fun _ => ((1 : ℝ) : ℂ)) (fun y => expSol (fun _ => ((1 : ℝ) : ℂ)) 0 t y) x) ∧
      |(0 : ℝ)| ^ (0 + 0 + 2) / ((0 + 0 + 2).factorial : ℝ) *
          Real.sqrt (∑ s ∈ hopReach 0 {0} 0 (0 + 1),
            ‖(hopApply 0 {0} (fun _ => ((1 : ℝ) : ℂ)))^[0 + 1] (siteDelta 0 0) s‖ ^ 2) *
          Real.sqrt (∑ s ∈ hopReach 0 {0} 0 (0 + 1),
            ‖(hopApply 0 {0} (fun _ => ((1 : ℝ) : ℂ)))^[0 + 1] (siteDelta 0 0) s‖ ^ 2) <
        ‖(expSol (fun _ => ((1 : ℝ) : ℂ)) 0 0 : (Fin 0 → ℤ) → ℂ) 0 -
          hopTaylor 0 {0} (fun _ => ((1 : ℝ) : ℂ)) (siteDelta 0 0) 0 (0 + 0 + 1) 0‖ := by
  refine ⟨fun ⟨_, h⟩ => ?_, ?_, fun ⟨h0, _⟩ => ?_, (expSol_solution _ _).2, ?_⟩
  · obtain ⟨w, hw, hwx⟩ := h 0
    have h0 : w = 0 := (hasDerivAt_const (0 : ℝ) (lp.single 2 0 1 : LatticeL2 0)).unique hw |>.symm
    have hx := hwx 0
    rw [h0, hopApply_dim0, single_apply_self] at hx
    have := congrArg Complex.im hx
    simp at this
  · rw [moment_rhs_dim0_zero, single_apply_self, hopTaylor_dim0_one, siteDelta_self]
    norm_num
  · have h1 := congrArg (fun v : LatticeL2 0 => (v : (Fin 0 → ℤ) → ℂ) 0) h0
    simp only [expSol_apply, single_apply_self] at h1
    simp at h1
  · rw [moment_rhs_dim0_zero, expSol_apply, hopTaylor_dim0_one, siteDelta_self]
    simp

/-- **Bite of the Taylor order in RES-M** (`d = 0`, `h(0) = 1`, `t = 1`): `|u(1, 0) − p_0(0)| = |e^i − 1| > 1/2`,
RES-M's right-hand side at `N = M = 0`; so `p_{N+M+1}` cannot be replaced by `p_{N+M}`. -/
theorem bite_moment_order :
    1 / 2 < ‖(expSol (fun _ => ((1 : ℝ) : ℂ)) (lp.single 2 0 1) 1 : (Fin 0 → ℤ) → ℂ) 0 -
      hopTaylor 0 {0} (fun _ => ((1 : ℝ) : ℂ)) (siteDelta 0 0) 1 (0 + 0) 0‖ := by
  rw [expSol_single, show (0 + 0 : ℕ) = 0 from rfl, hopTaylor_order_zero, siteDelta_self]
  have e : Complex.I * ((1 : ℝ) : ℂ) * ((1 : ℝ) : ℂ) = Complex.I := by push_cast; ring
  rw [e]
  exact norm_exp_I_sub_one

/-- **Bite of the exponent in RES-M** (`d = 0`, `h(0) = 1`, `t = 10`): `|u − p_1| ≥ 10 − sin 10 ≥ 9 > 5 = 10/2!`; so
`|t|^{N+M+2}` cannot be replaced by `|t|^{N+M+1}`. -/
theorem bite_moment_exponent :
    5 < ‖(expSol (fun _ => ((1 : ℝ) : ℂ)) (lp.single 2 0 1) 10 : (Fin 0 → ℤ) → ℂ) 0 -
      hopTaylor 0 {0} (fun _ => ((1 : ℝ) : ℂ)) (siteDelta 0 0) 10 (0 + 0 + 1) 0‖ := by
  rw [moment_lhs_dim0]
  have him : (Complex.exp (((1 * 10 : ℝ) : ℂ) * Complex.I) - (1 + ((1 * 10 : ℝ) : ℂ) * Complex.I)).im =
      Real.sin (1 * 10) - 1 * 10 := by
    rw [Complex.sub_im, Complex.exp_ofReal_mul_I_im]
    simp
  have hn := Complex.abs_im_le_norm (Complex.exp (((1 * 10 : ℝ) : ℂ) * Complex.I) -
    (1 + ((1 * 10 : ℝ) : ℂ) * Complex.I))
  rw [him] at hn
  have h1 := Real.sin_le_one (1 * 10)
  have h2 := neg_le_abs (Real.sin (1 * 10) - 1 * 10)
  linarith

/-- **Bite of the factorial in RES-M** (`d = 0`, `h(0) = 1`, `t = 1/10`): `|u − p_1| > 1/600 = (1/10)²/3!`; so
`(N+M+2)!` cannot be replaced by `(N+M+3)!`. -/
theorem bite_moment_factorial :
    1 / 600 < ‖(expSol (fun _ => ((1 : ℝ) : ℂ)) (lp.single 2 0 1) (1 / 10) : (Fin 0 → ℤ) → ℂ) 0 -
      hopTaylor 0 {0} (fun _ => ((1 : ℝ) : ℂ)) (siteDelta 0 0) (1 / 10) (0 + 0 + 1) 0‖ := by
  rw [moment_lhs_dim0]
  have h := exp_taylor_one_lower (1 * (1 / 10)) (by norm_num [abs_of_pos])
  norm_num at h ⊢
  linarith

/-- **Bites of the two norms in RES-M** (`d = 0`, `N = M = 0`): with `h(0) = 1/2`, `t = 1`, `|u − p_1| > 1/16`, which
is RES-M's right-hand side with the first norm squared (`(1/2)·(1/4)·(1/2)`); with `h(0) = 2`, `t = 1/10`,
`|u − p_1| > 1/100`, which is the right-hand side with `H^{N+1} δ_y` replaced by `H^N δ_y` (`(1/200)·1·2`). -/
theorem bite_moment_norms :
    1 / 16 < ‖(expSol (fun _ => ((1 / 2 : ℝ) : ℂ)) (lp.single 2 0 1) 1 : (Fin 0 → ℤ) → ℂ) 0 -
      hopTaylor 0 {0} (fun _ => ((1 / 2 : ℝ) : ℂ)) (siteDelta 0 0) 1 (0 + 0 + 1) 0‖ ∧
    1 / 100 < ‖(expSol (fun _ => ((2 : ℝ) : ℂ)) (lp.single 2 0 1) (1 / 10) : (Fin 0 → ℤ) → ℂ) 0 -
      hopTaylor 0 {0} (fun _ => ((2 : ℝ) : ℂ)) (siteDelta 0 0) (1 / 10) (0 + 0 + 1) 0‖ := by
  rw [moment_lhs_dim0, moment_lhs_dim0]
  have h1 := exp_taylor_one_lower (1 / 2 * 1) (by norm_num [abs_of_pos])
  have h2 := exp_taylor_one_lower (2 * (1 / 10)) (by norm_num [abs_of_pos])
  norm_num at h1 h2 ⊢
  constructor <;> linarith

/-- `Σ_{s ∈ R_1(0)} |(H δ_0)(s)|² = |h(e)|² + |h(−e)|² + h(0)² = 259/225` (`d = 1` Hermitian data). -/
theorem walkSq_herm1_zero :
    ∑ s ∈ hopReach 1 hermS1 0 (0 + 1), ‖(hopApply 1 hermS1 hermH1)^[0 + 1] (siteDelta 1 0) s‖ ^ 2 = 259 / 225 := by
  have hn1 : latticeUnit 1 0 ∉ ({-latticeUnit 1 0, 0} : Finset (Fin 1 → ℤ)) := by
    simp [e1_ne_neg, latticeUnit_ne_zero]
  have hn2 : -latticeUnit 1 0 ∉ ({0} : Finset (Fin 1 → ℤ)) := by simp [latticeUnit_ne_zero]
  rw [show (0 + 1 : ℕ) = 1 from rfl, hopReach_herm1_zero]
  simp only [iterate_herm1]
  rw [hermS1, Finset.sum_insert hn1, Finset.sum_insert hn2, Finset.sum_singleton]
  have a1 : walk3 ((1 + 2 * Complex.I) / 3) ((1 - 2 * Complex.I) / 3) (1 / 5) ((0 : Fin 1 → ℤ) 0) 1
      (latticeUnit 1 0 0) = (1 + 2 * Complex.I) / 3 := by norm_num [walk3, latticeUnit_self]
  have a2 : walk3 ((1 + 2 * Complex.I) / 3) ((1 - 2 * Complex.I) / 3) (1 / 5) ((0 : Fin 1 → ℤ) 0) 1
      ((-latticeUnit 1 0) 0) = (1 - 2 * Complex.I) / 3 := by norm_num [walk3, latticeUnit_self]
  have a3 : walk3 ((1 + 2 * Complex.I) / 3) ((1 - 2 * Complex.I) / 3) (1 / 5) ((0 : Fin 1 → ℤ) 0) 1
      ((0 : Fin 1 → ℤ) 0) = ((1 / 5 : ℝ) : ℂ) := by norm_num [walk3]
  rw [a1, a2, a3, norm_hermH1_e, norm_hermH1_neg_e, Complex.norm_real, Real.norm_eq_abs]
  simp only [div_pow, Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num), sq_abs]
  norm_num

/-- The same at the source `e`: `Σ_{s ∈ R_1(e)} |(H δ_e)(s)|² = 259/225` (`R_1(e) = {e, 2e, 0}`). -/
theorem walkSq_herm1_e :
    ∑ s ∈ hopReach 1 hermS1 (latticeUnit 1 0) (0 + 1),
      ‖(hopApply 1 hermS1 hermH1)^[0 + 1] (siteDelta 1 (latticeUnit 1 0)) s‖ ^ 2 = 259 / 225 := by
  rw [show (0 + 1 : ℕ) = 1 from rfl, hopReach_herm1_e, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton]
  simp only [iterate_herm1]
  have a1 : walk3 ((1 + 2 * Complex.I) / 3) ((1 - 2 * Complex.I) / 3) (1 / 5) (latticeUnit 1 0 0) 1
      (latticeUnit 1 0 0) = ((1 / 5 : ℝ) : ℂ) := by norm_num [walk3, latticeUnit_self]
  have a2 : walk3 ((1 + 2 * Complex.I) / 3) ((1 - 2 * Complex.I) / 3) (1 / 5) (latticeUnit 1 0 0) 1
      (![2] 0) = (1 + 2 * Complex.I) / 3 := by norm_num [walk3, latticeUnit_self]
  have a3 : walk3 ((1 + 2 * Complex.I) / 3) ((1 - 2 * Complex.I) / 3) (1 / 5) (latticeUnit 1 0 0) 1
      ((0 : Fin 1 → ℤ) 0) = (1 - 2 * Complex.I) / 3 := by norm_num [walk3, latticeUnit_self]
  rw [a1, a2, a3, norm_hermH1_e, norm_hermH1_neg_e, Complex.norm_real, Real.norm_eq_abs]
  simp only [div_pow, Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num), sq_abs]
  norm_num

/-- RES-M's right-hand side at the `d = 1` Hermitian data, `y = 0`, `x = e`, `t = 1/4`, `N = M = 0`:
`(1/16)/2 · √(259/225) · √(259/225) = 259/7200`. -/
theorem moment_rhs_herm1 :
    |(1 / 4 : ℝ)| ^ (0 + 0 + 2) / ((0 + 0 + 2).factorial : ℝ) *
        Real.sqrt (∑ s ∈ hopReach 1 hermS1 0 (0 + 1), ‖(hopApply 1 hermS1 hermH1)^[0 + 1] (siteDelta 1 0) s‖ ^ 2) *
        Real.sqrt (∑ s ∈ hopReach 1 hermS1 (latticeUnit 1 0) (0 + 1),
          ‖(hopApply 1 hermS1 hermH1)^[0 + 1] (siteDelta 1 (latticeUnit 1 0)) s‖ ^ 2) = 259 / 7200 := by
  rw [walkSq_herm1_zero, walkSq_herm1_e, mul_assoc, Real.mul_self_sqrt (by norm_num)]
  norm_num [Nat.factorial]

/-- **The regime where RES-M is stronger than FRG-T and than the trivial bound** (`d = 1` Hermitian data, `t = 1/4`,
order 1): RES-M's radius `259/7200` is below FRG-T's (proved) radius `((2√5/3 + 1/5)/4)²/2 > 1/12` and below `1/25`.
-/
theorem moment_beats_taylor : (259 / 7200 : ℝ) < ((2 * Real.sqrt 5 / 3 + 1 / 5) / 4) ^ 2 / 2 ∧
    (259 / 7200 : ℝ) < 1 / 25 := by
  obtain ⟨s1, -⟩ := sqrt5_bounds
  constructor
  · nlinarith
  · norm_num

/-- RES-M's right-hand side at the `d = 1` Hermitian data, `x = y = 0`, `t = 1/4`, `N = M = 0`: `259/7200`. -/
theorem moment_rhs_herm1_zero :
    |(1 / 4 : ℝ)| ^ (0 + 0 + 2) / ((0 + 0 + 2).factorial : ℝ) *
        Real.sqrt (∑ s ∈ hopReach 1 hermS1 0 (0 + 1), ‖(hopApply 1 hermS1 hermH1)^[0 + 1] (siteDelta 1 0) s‖ ^ 2) *
        Real.sqrt (∑ s ∈ hopReach 1 hermS1 0 (0 + 1), ‖(hopApply 1 hermS1 hermH1)^[0 + 1] (siteDelta 1 0) s‖ ^ 2) =
      259 / 7200 := by
  rw [walkSq_herm1_zero, mul_assoc, Real.mul_self_sqrt (by norm_num)]
  norm_num [Nat.factorial]

/-- The Taylor polynomial `p_1` of `δ_0` at the `d = 1` Hermitian data, `t = 1/4`: `p_1(0) = 1 + i/20`,
`p_1(e) = (i/4)(1 + 2i)/3`. -/
theorem taylor_herm1_one :
    hopTaylor 1 hermS1 hermH1 (siteDelta 1 0) (1 / 4) (0 + 0 + 1) 0 = 1 + Complex.I / 20 ∧
      hopTaylor 1 hermS1 hermH1 (siteDelta 1 0) (1 / 4) (0 + 0 + 1) (latticeUnit 1 0) =
        Complex.I / 4 * ((1 + 2 * Complex.I) / 3) := by
  have e0 := iterate_herm1 0 1 0
  have e1 := iterate_herm1 0 1 (latticeUnit 1 0)
  rw [Function.iterate_one] at e0 e1
  have a0 : walk3 ((1 + 2 * Complex.I) / 3) ((1 - 2 * Complex.I) / 3) (1 / 5) ((0 : Fin 1 → ℤ) 0) 1
      ((0 : Fin 1 → ℤ) 0) = 1 / 5 := by norm_num [walk3]
  have a1 : walk3 ((1 + 2 * Complex.I) / 3) ((1 - 2 * Complex.I) / 3) (1 / 5) ((0 : Fin 1 → ℤ) 0) 1
      (latticeUnit 1 0 0) = (1 + 2 * Complex.I) / 3 := by norm_num [walk3, latticeUnit_self]
  rw [show (0 + 0 + 1 : ℕ) = 1 from rfl, hopTaylor_order_one, hopTaylor_order_one, e0, e1, a0, a1, siteDelta_self,
    siteDelta_of_ne _ latticeUnit_ne_zero]
  constructor
  · push_cast
    ring
  · push_cast
    ring

/-! ### Form B: consequences of the statements -/

/-- **SPLIT-T at `q = 0`**: for every Hermitian hopping, `(H^p δ_y)(x) = conj((H^p δ_x)(y))` if `y ∈ R_p(x)`, else
`0`. (At `p = 0` SPLIT-T is the tautology `(H^q δ_y)(x) = (H^q δ_y)(x)`; see `walk_rhs_p_zero`.) -/
theorem walk_q_zero (hT : SplitWalkStatement) (d : ℕ) (S : Finset (Fin d → ℤ)) (h : (Fin d → ℤ) → ℂ)
    (hH : IsHermitianHopping d S h) (x y : Fin d → ℤ) (p : ℕ) :
    (hopApply d S h)^[p] (siteDelta d y) x =
      if y ∈ hopReach d S x p then (starRingEnd ℂ) ((hopApply d S h)^[p] (siteDelta d x) y) else 0 := by
  have e := hT d S h hH x y p 0
  rw [add_zero] at e
  rw [e]
  simp only [Function.iterate_zero, id, siteDelta, mul_ite, mul_one, mul_zero]
  exact Finset.sum_ite_eq' _ _ _

/-- **SPLIT-T gives the symmetry** `(H^k δ_y)(x) = conj((H^k δ_x)(y))` for every Hermitian hopping, all sites and all
`k` (both branches of `walk_q_zero`, no support argument). -/
theorem walk_symm (hT : SplitWalkStatement) (d : ℕ) (S : Finset (Fin d → ℤ)) (h : (Fin d → ℤ) → ℂ)
    (hH : IsHermitianHopping d S h) (x y : Fin d → ℤ) (k : ℕ) :
    (hopApply d S h)^[k] (siteDelta d y) x = (starRingEnd ℂ) ((hopApply d S h)^[k] (siteDelta d x) y) := by
  have hA := walk_q_zero hT d S h hH x y k
  have hB := walk_q_zero hT d S h hH y x k
  by_cases hy : y ∈ hopReach d S x k
  · rw [hA, ite_eq_left hy]
  · have hA0 : (hopApply d S h)^[k] (siteDelta d y) x = 0 := by rw [hA, ite_eq_right hy]
    rw [hA0, hB, hA0]
    simp

/-- **SPLIT-T on the diagonal**: `(H^{2k} δ_y)(y) = Σ_{s ∈ R_k(y)} |(H^k δ_y)(s)|²`, a nonnegative real, for every
Hermitian hopping. -/
theorem walk_diag (hT : SplitWalkStatement) (d : ℕ) (S : Finset (Fin d → ℤ)) (h : (Fin d → ℤ) → ℂ)
    (hH : IsHermitianHopping d S h) (y : Fin d → ℤ) (k : ℕ) :
    (hopApply d S h)^[k + k] (siteDelta d y) y =
      ((∑ s ∈ hopReach d S y k, ‖(hopApply d S h)^[k] (siteDelta d y) s‖ ^ 2 : ℝ) : ℂ) := by
  rw [hT d S h hH y y k k]
  push_cast
  exact Finset.sum_congr rfl fun s _ => Complex.conj_mul' _

/-- **SPLIT-T on the diagonal, the `d = 1` Hermitian data**: `(H² δ_0)(0) = 259/225`, the value computed directly in
`herm1_two_steps`. -/
theorem walk_diag_herm1 (hT : SplitWalkStatement) :
    (hopApply 1 hermS1 hermH1)^[1 + 1] (siteDelta 1 0) 0 = 259 / 225 := by
  rw [walk_diag hT 1 hermS1 hermH1 isHermitian_herm1 0 1]
  have := walkSq_herm1_zero
  rw [show (0 + 1 : ℕ) = 1 from rfl] at this
  rw [this]
  push_cast
  ring

/-- **SPLIT-T on the `d = 1` Hermitian data** (`x = e`, `y = −e`, `p = 1`, `q = 2`): the half-depth sum gives
`(H³ δ_{−e})(e) = (−3 + 4i)/15`, the value computed directly in `walk_instance_one_two`. -/
theorem walk_herm1 (hT : SplitWalkStatement) :
    (hopApply 1 hermS1 hermH1)^[1 + 2] (siteDelta 1 (-latticeUnit 1 0)) (latticeUnit 1 0) =
      (-3 + 4 * Complex.I) / 15 := by
  rw [hT 1 hermS1 hermH1 isHermitian_herm1 (latticeUnit 1 0) (-latticeUnit 1 0) 1 2]
  exact walk_instance_one_two.2

/-- **SPLIT-G on the diagonal**: `W^{(y)}_{2k}(y) = Σ_{s ∈ R_k(y)} N(W^{(y)}_k(s))` (`N` the Gaussian norm), an
integer: imaginary part `0`, real part `≥ 0`, for all numerators with `S = −S` and `c(−z) = conj c(z)`. -/
theorem gauss_diag (hG : SplitGaussWalkStatement) (d : ℕ) (S : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → GaussianInt)
    (hc : ∀ z ∈ S, -z ∈ S ∧ c (-z) = star (c z)) (y : Fin d → ℤ) (k : ℕ) :
    gaussWalk d S c y (k + k) y = ((∑ s ∈ hopReach d S y k, (gaussWalk d S c y k s).norm : ℤ) : GaussianInt) ∧
      (gaussWalk d S c y (k + k) y).im = 0 ∧ 0 ≤ (gaussWalk d S c y (k + k) y).re := by
  have e : gaussWalk d S c y (k + k) y =
      ((∑ s ∈ hopReach d S y k, (gaussWalk d S c y k s).norm : ℤ) : GaussianInt) := by
    rw [hG d S c hc y y k k, Int.cast_sum]
    exact Finset.sum_congr rfl fun s _ => by rw [Zsqrtd.norm_eq_mul_conj, mul_comm]
  refine ⟨e, ?_, ?_⟩
  · rw [e, Zsqrtd.im_intCast]
  · rw [e, Zsqrtd.re_intCast]
    exact Finset.sum_nonneg fun s _ => Zsqrtd.norm_nonneg (by norm_num) _

/-- **SPLIT-G with the proved PROP-R, the relation to `hopTaylor`** at order 2: under the hypotheses of both, the
Taylor polynomial `p_2(x)` at `t = a/b` is `A_2(x)/((b D)² 2!)` with the depth-2 walk `W_2(x)` replaced by the
half-depth sum `Σ_{s ∈ R_1(x)} conj(W^{(x)}_1(s)) W^{(y)}_1(s)`. -/
theorem gauss_taylor_two (hG : SplitGaussWalkStatement) (d : ℕ) (S : Finset (Fin d → ℤ)) (h : (Fin d → ℤ) → ℂ)
    (c : (Fin d → ℤ) → GaussianInt) (D : ℕ) (hD : 0 < D) (hh : ∀ z ∈ S, h z = GaussianInt.toComplex (c z) / (D : ℂ))
    (hc : ∀ z ∈ S, -z ∈ S ∧ c (-z) = star (c z)) (a : ℤ) (b : ℕ) (hb : 0 < b) (y x : Fin d → ℤ) :
    hopTaylor d S h (siteDelta d y) ((a : ℝ) / (b : ℝ)) 2 x =
      GaussianInt.toComplex (((b * D * 2 : ℕ) : GaussianInt) *
          (((b * D * 1 : ℕ) : GaussianInt) * (if x = y then 1 else 0) + (⟨0, a⟩ : GaussianInt) ^ 1 *
            gaussWalk d S c y 1 x) +
        (⟨0, a⟩ : GaussianInt) ^ 2 *
          ∑ s ∈ hopReach d S x 1, star (gaussWalk d S c x 1 s) * gaussWalk d S c y 1 s) /
        (((b * D : ℕ) : ℂ) ^ 2 * ((2 : ℕ).factorial : ℂ)) := by
  rw [OscInt.API.finiteRangeRecurrence d S h c D hD hh a b hb y 2 x, ← hG d S c hc x y 1 1]
  rfl

/-- **SPLIT-G with the proved PROP-R on the `d = 1` data** (`c/15`, `t = 1/4`, `x = y = 0`): the half-depth sum
`W_2(0) = 259` gives `A_2(0) = 6941 + 360i` and `p_2(0) = 1 + i/20 − 259/7200`. -/
theorem gauss_taylor_herm1 (hG : SplitGaussWalkStatement) :
    hopTaylor 1 hermS1 hermH1 (siteDelta 1 0) (((1 : ℤ) : ℝ) / ((4 : ℕ) : ℝ)) 2 0 =
      1 + Complex.I / 20 - 259 / 7200 := by
  rw [gauss_taylor_two hG 1 hermS1 hermH1 herm1C 15 (by norm_num) herm1_eq_c herm1C_hermitian 1 4 (by norm_num) 0 0]
  have hA : ((4 * 15 * 2 : ℕ) : GaussianInt) * (((4 * 15 * 1 : ℕ) : GaussianInt) *
      (if (0 : Fin 1 → ℤ) = 0 then 1 else 0) + (⟨0, 1⟩ : GaussianInt) ^ 1 * gaussWalk 1 hermS1 herm1C 0 1 0) +
      (⟨0, 1⟩ : GaussianInt) ^ 2 * ∑ s ∈ hopReach 1 hermS1 0 1,
        star (gaussWalk 1 hermS1 herm1C 0 1 s) * gaussWalk 1 hermS1 herm1C 0 1 s = ⟨6941, 360⟩ := by decide
  rw [hA, GaussianInt.toComplex_def']
  push_cast
  norm_num [Nat.factorial]
  ring

/-- **RES-M with the proved FRG-E** at the `d = 1` Hermitian data, datum `δ_0`, `t = 1/4`, `N = M = 0`:
`|u − (1 + i/20)| ≤ 259/7200` at `0` and `|u − (i/4)h(e)| ≤ 259/7200` at `e`, so `Re u(1/4, e) < 0` and
`u(1/4, e) ≠ 0`. FRG-T (proved) gives only the radius `((2√5/3 + 1/5)/4)²/2 > 1/12` there (`moment_beats_taylor`). -/
theorem moment_herm1 (hM : SplitMomentStatement) :
    ∃ u : ℝ → LatticeL2 1, IsFiniteRangeSolution 1 hermS1 hermH1 (lp.single 2 0 1) u ∧
      ‖u (1 / 4) 0 - (1 + Complex.I / 20)‖ ≤ 259 / 7200 ∧
      ‖u (1 / 4) (latticeUnit 1 0) - Complex.I / 4 * ((1 + 2 * Complex.I) / 3)‖ ≤ 259 / 7200 ∧
      (u (1 / 4) (latticeUnit 1 0)).re < 0 ∧ u (1 / 4) (latticeUnit 1 0) ≠ 0 := by
  obtain ⟨u, hu⟩ := (OscInt.API.finiteRangeExistsUnique 1 hermS1 hermH1 (lp.single 2 0 1)).exists
  have h0 := hM 1 hermS1 hermH1 isHermitian_herm1 0 u hu (1 / 4) 0 0 0
  have h1 := hM 1 hermS1 hermH1 isHermitian_herm1 0 u hu (1 / 4) 0 0 (latticeUnit 1 0)
  rw [moment_rhs_herm1_zero, taylor_herm1_one.1] at h0
  rw [moment_rhs_herm1, taylor_herm1_one.2] at h1
  have hre := (abs_le.mp ((Complex.abs_re_le_norm _).trans h1)).2
  have hc : (Complex.I / 4 * ((1 + 2 * Complex.I) / 3)).re = -1 / 6 := by
    simp [Complex.mul_re]
    norm_num
  rw [Complex.sub_re, hc] at hre
  refine ⟨u, hu, h0, h1, by linarith, fun hz => ?_⟩
  rw [hz, Complex.zero_re] at hre
  linarith

/-- **RES-M with the proved PROP-P on one solution** (`d = 1` Hermitian data, datum `δ_0`, `t = 1/4`, `x = e`): RES-M
puts `|u(1/4, e)|²` in `[1/50, 1/20]`; the proved PROP-P (`OscInt.API.finiteRangeEnclosure`, order 1) puts it in
`[1/200, 1/10]`. The two enclosures of the same number are consistent, and RES-M's is narrower. -/
theorem moment_enclosure_herm1 (hM : SplitMomentStatement) :
    ∃ u : ℝ → LatticeL2 1, IsFiniteRangeSolution 1 hermS1 hermH1 (lp.single 2 0 1) u ∧
      1 / 50 ≤ ‖u (1 / 4) (latticeUnit 1 0)‖ ^ 2 ∧ ‖u (1 / 4) (latticeUnit 1 0)‖ ^ 2 ≤ 1 / 20 ∧
      1 / 200 ≤ ‖u (1 / 4) (latticeUnit 1 0)‖ ^ 2 ∧ ‖u (1 / 4) (latticeUnit 1 0)‖ ^ 2 ≤ 1 / 10 := by
  obtain ⟨u, hu⟩ := (OscInt.API.finiteRangeExistsUnique 1 hermS1 hermH1 (lp.single 2 0 1)).exists
  refine ⟨u, hu, ?_⟩
  have h1 := hM 1 hermS1 hermH1 isHermitian_herm1 0 u hu (1 / 4) 0 0 (latticeUnit 1 0)
  rw [moment_rhs_herm1, taylor_herm1_one.2] at h1
  have t1 : hopTaylor 1 hermS1 hermH1 (siteDelta 1 0) (1 / 4) 1 (latticeUnit 1 0) =
      Complex.I / 4 * ((1 + 2 * Complex.I) / 3) := taylor_herm1_one.2
  obtain ⟨-, -, -, h4, h5, -⟩ :=
    OscInt.API.finiteRangeEnclosure 1 hermS1 hermH1 isHermitian_herm1 (lp.single 2 0 1) u hu (1 / 4) 1
      (latticeUnit 1 0)
  rw [← siteDelta_eq_single, t1, norm_single_one, mul_one] at h4 h5
  obtain ⟨-, -, hn⟩ := herm1_centre
  rw [hn] at h4 h5
  have lo := norm_sub_norm_le (Complex.I / 4 * ((1 + 2 * Complex.I) / 3)) (u (1 / 4) (latticeUnit 1 0))
  have up := norm_sub_norm_le (u (1 / 4) (latticeUnit 1 0)) (Complex.I / 4 * ((1 + 2 * Complex.I) / 3))
  rw [norm_sub_rev, hn] at lo
  rw [hn] at up
  have s1 := sqrt5_bounds.1
  have s2 : Real.sqrt 5 < 56 / 25 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  obtain ⟨r0, r1⟩ := radius_herm1
  have hw0 := norm_nonneg (u (1 / 4) (latticeUnit 1 0))
  have a1 : 1061 / 7200 ≤ ‖u (1 / 4) (latticeUnit 1 0)‖ := by linarith
  have a2 : ‖u (1 / 4) (latticeUnit 1 0)‖ ≤ 1603 / 7200 := by linarith
  have q1 := pow_le_pow_left₀ (by norm_num) a1 2
  have q2 := pow_le_pow_left₀ hw0 a2 2
  refine ⟨by norm_num at q1; linarith, by norm_num at q2; linarith, ?_, ?_⟩
  · have hm : 1 / 12 ≤ max 0 (Real.sqrt 5 / 12 - hopRadius (hopMass 1 hermS1 hermH1) (1 / 4) 1) :=
      le_max_of_le_right (by linarith)
    have := pow_le_pow_left₀ (by norm_num) hm 2
    linarith
  · have hb := h4.trans (min_le_right _ _)
    have := pow_le_pow_left₀ hw0 hb 2
    nlinarith

/-- **RES-M at a one-site datum is attained to within 1%** (consistency, `d = 0`, `h(0) = 1`, `t = 1/10`, `N = M =
0`): RES-M gives `|u − p_1| ≤ 1/200`, and Mathlib's cosine bound gives `|u − p_1| > (99/100)/200`. -/
theorem moment_sharp (hM : SplitMomentStatement) :
    (99 / 100 : ℝ) * (1 / 200) <
        ‖(expSol (fun _ => ((1 : ℝ) : ℂ)) (lp.single 2 0 1) (1 / 10) : (Fin 0 → ℤ) → ℂ) 0 -
          hopTaylor 0 {0} (fun _ => ((1 : ℝ) : ℂ)) (siteDelta 0 0) (1 / 10) (0 + 0 + 1) 0‖ ∧
      ‖(expSol (fun _ => ((1 : ℝ) : ℂ)) (lp.single 2 0 1) (1 / 10) : (Fin 0 → ℤ) → ℂ) 0 -
          hopTaylor 0 {0} (fun _ => ((1 : ℝ) : ℂ)) (siteDelta 0 0) (1 / 10) (0 + 0 + 1) 0‖ ≤ 1 / 200 := by
  obtain ⟨hH, hu, hlow⟩ := bite_moment_constant
  have hup := hM 0 {0} _ hH 0 _ hu (1 / 10) 0 0 0
  have hr : (|(1 / 10 : ℝ)| ^ (0 + 0 + 2) / ((0 + 0 + 2).factorial : ℝ) *
      Real.sqrt (∑ s ∈ hopReach 0 {0} 0 (0 + 1),
        ‖(hopApply 0 {0} (fun _ => ((1 : ℝ) : ℂ)))^[0 + 1] (siteDelta 0 0) s‖ ^ 2) *
      Real.sqrt (∑ s ∈ hopReach 0 {0} 0 (0 + 1),
        ‖(hopApply 0 {0} (fun _ => ((1 : ℝ) : ℂ)))^[0 + 1] (siteDelta 0 0) s‖ ^ 2)) = 1 / 200 := by
    rw [moment_rhs_dim0_zero]
    norm_num
  rw [hr] at hlow hup
  exact ⟨hlow, hup⟩

/-- **RES-M at `d = 0` is FRG-T's bound** (consistency): for `h(0) = r` real and the explicit solution,
`|u(t, 0) − p_{N+M+1}(0)| ≤ r_{N+M+1}` for the mass `|r|`, every `t`, `N`, `M`; on one site both radii coincide. -/
theorem moment_dim0 (hM : SplitMomentStatement) (r t : ℝ) (N M : ℕ) :
    ‖(expSol (fun _ => (r : ℂ)) (lp.single 2 0 1) t : (Fin 0 → ℤ) → ℂ) 0 -
        hopTaylor 0 {0} (fun _ => (r : ℂ)) (siteDelta 0 0) t (N + M + 1) 0‖ ≤
      hopRadius (hopMass 0 {0} (fun _ => (r : ℂ))) t (N + M + 1) := by
  rw [← moment_rhs_dim0]
  exact hM 0 {0} _ (isHermitian_dim0 r) 0 _ (expSol_solution _ _) t N M 0

/-- **RES-M for `S = ∅`** (`d = 1`, any `h`): every solution with datum `δ_y` is `δ_y` at every time (the radius is
`0`), the constant solution that the proved FRG-E makes unique. -/
theorem moment_empty (hM : SplitMomentStatement) (h : (Fin 1 → ℤ) → ℂ) (y : Fin 1 → ℤ) (u : ℝ → LatticeL2 1)
    (hu : IsFiniteRangeSolution 1 ∅ h (lp.single 2 y 1) u) (t : ℝ) (x : Fin 1 → ℤ) : u t x = siteDelta 1 y x := by
  have hz : ∀ (w : Fin 1 → ℤ) (k : ℕ) (s : Fin 1 → ℤ), (hopApply 1 ∅ h)^[k + 1] (siteDelta 1 w) s = 0 := by
    intro w k s
    rw [Function.iterate_succ_apply', hopApply, Finset.sum_empty]
  have e := hM 1 ∅ h (isHermitian_empty 1 h) y u hu t 0 0 x
  simp only [hz, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero,
    Real.sqrt_zero, mul_zero, hopTaylor_empty] at e
  exact sub_eq_zero.mp (norm_le_zero_iff.mp e)

/-- **SPLIT-T and RES-M together, on the diagonal**: for every Hermitian hopping and solution with datum `δ_y`, `|u(t,
y) − p_{2N+1}(y)| ≤ |t|^{2N+2}/(2N+2)! · |(H^{2N+2} δ_y)(y)|`: the moment radius at `x = y`, `M = N` is the size of
the next Taylor term. -/
theorem walk_moment_diag (hT : SplitWalkStatement) (hM : SplitMomentStatement) (d : ℕ) (S : Finset (Fin d → ℤ))
    (h : (Fin d → ℤ) → ℂ) (hH : IsHermitianHopping d S h) (y : Fin d → ℤ) (u : ℝ → LatticeL2 d)
    (hu : IsFiniteRangeSolution d S h (lp.single 2 y 1) u) (t : ℝ) (N : ℕ) :
    ‖u t y - hopTaylor d S h (siteDelta d y) t (N + N + 1) y‖ ≤
      |t| ^ (N + N + 2) / ((N + N + 2).factorial : ℝ) * ‖(hopApply d S h)^[N + N + 2] (siteDelta d y) y‖ := by
  have e := hM d S h hH y u hu t N N y
  have hA : 0 ≤ ∑ s ∈ hopReach d S y (N + 1), ‖(hopApply d S h)^[N + 1] (siteDelta d y) s‖ ^ 2 :=
    Finset.sum_nonneg fun s _ => sq_nonneg _
  rw [mul_assoc, Real.mul_self_sqrt hA] at e
  have hD := walk_diag hT d S h hH y (N + 1)
  rw [show N + 1 + (N + 1) = N + N + 2 by ring] at hD
  rw [hD, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hA]
  exact e

end OscInt.API.SplitTaylorSanity
