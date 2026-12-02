/-
Copyright (c) 2026 Thomas Falk III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Falk III
SPDX-License-Identifier: Apache-2.0
-/
import OscInt.Statements.GlobalResidual
import OscInt.Front.FiniteRangePropagationSanity
import OscInt.Front.FiniteRangePropagationFinal
import OscInt.Front.FiniteRangeFinal

/-! # Sanity theorems through the batch-RESG statement constants

As for batches FRG, PRP, SPLIT and CONE (lessons 33, 38, 44, 47): every theorem about a draft statement of
`OscInt/Statements/GlobalResidual.lean` takes that statement constant as its hypothesis, discharges its hypotheses on
closed data and concludes its conclusion there (form B); the unconditional theorems (form A) evaluate the shared
definitions `finiteL2`, `resSupport`, `resCoeff`, `polyPairing`, `resEnergy`, `resBernstein` on closed data, prove
the algebra of the definitions that the prose asserts (the residual of the exact Taylor candidate), and show that
each hypothesis and each part of the bounds matters (bites). No theorem here proves, or uses a proof of, RES-G, RES-B
or RES-D, or a lemma of their route (the derivative of `‖u(s t) − V(s)‖`, a Duhamel or Gronwall step, the support of
the residual for a general candidate, `E ≥ 0` in general, the Bernstein partition, the duality identity). The proved
batch-FRG theorems (`OscInt.API.finiteRangeExistsUnique`, `finiteRangeNorm`, `finiteRangeTaylor`) and the explicit
solutions of the FRG and PRP sanity layers (`const_solution` for a zero hopping, `expSol` on one site) supply
solutions and lower ends for `|u(t, x)|`. Planted copies: `docs/replay/plants/2026-12-02-RESG/`.

Data:
* `S = ∅` in `d = 1` (every solution is constant, so errors are exact): candidates on the two sites `T = {2, −3}`
  with complex coefficients, `v_0 = (2 − i, −1 + 2i)`, `c = (3 + 4i, i/3)`: `candL = v_0 + s c` (`N = 1`),
  `candQ = v_0 + (s − s²/2) c` and `candR = v_0 + (s − s²/4) c` (`N = 2`), `candS = v_0 + s c/10`, `candP = 5f + s f`;
  data `dataF = v_0` and `dataG ≠ v_0`; dual candidate `dualW` on `T′ = {2, 5}` (one site shared with `T`), read
  with `M = 0` and `M = 1`; times `7` and `−5`.
* `t = 0` on the complex stencil `{e, −e, 0}`, `h(±e) = (1 ± 2i)/3`, `h(0) = 1/5` (batch FRG's `hermS1`,
  `hermH1`), every datum `f ∈ ℓ²(ℤ)` and every `s ∈ [0, 1]`.
* One site (`d = 0`, `S = {0}`): `h(0) = 1` with the explicit solution `e^{it} a` (every real `t`, complex `a`), and
  the non-Hermitian `h(0) = −i` with `e^{t}`.
* `d = 1`, `S = {e, −e}`, `h = 1` (batch PRP's `pmS`, `pmH`): the exact Taylor candidate of order `1` for `δ_0`
  (`pmCand`, `T = {−1, 0, 1}`, residual on `{−2, …, 2}`), every real `t` and `s ∈ [0, 1]`; the constant candidate.
* Every `d`, `S`, `h`: the constant candidate `δ_0` (`E = t² Σ_{z ∈ S} |h(z)|²`), with instances on the complex
  `d = 1` data and the range-2 complex data in `ℤ²`; the zero candidate `T = ∅`; the zero dual candidate `T′ = ∅`.
* Bites: the Hermitian hypothesis (RES-G, RES-B, RES-D); the exterior sites `T + S`; the support hypothesis; the
  mismatch term; `s ∈ [0, 1]`; `√(s E)` against `s √E`; the size of `E` (attained up to a second site); the time
  `s t`; the powers `s^j`; `v_0` in the mismatch; the Bernstein weights and norms; the parts and signs of RES-D's
  centre and both factors of its radius.
* What this layer cannot see is listed in the plant record (equivalent plants and true weakenings).
-/

namespace OscInt.API.GlobalResidualSanity

open OscInt.Statements OscInt.API.LatticeGroupSanity OscInt.API.FiniteRangeSanity
  OscInt.API.FiniteRangePropagationSanity

/-! ### `finiteL2`, `resSupport`, `polyPairing`: the definitions on closed data -/

/-- **Coordinates of `finiteL2`**: `c x` on `T`, `0` outside. -/
theorem finiteL2_apply (d : ℕ) (T : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ) (x : Fin d → ℤ) :
    (finiteL2 d T c : (Fin d → ℤ) → ℂ) x = if x ∈ T then c x else 0 := by
  rw [finiteL2, lp.coeFn_sum, Finset.sum_apply]
  simp only [lp.single_apply, Pi.single_apply]
  exact Finset.sum_ite_eq T x c

/-- Coordinates of `finiteL2` outside `T` are `0`, whatever `c` is there. -/
theorem finiteL2_outside (d : ℕ) (T : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ) (x : Fin d → ℤ) (hx : x ∉ T) :
    (finiteL2 d T c : (Fin d → ℤ) → ℂ) x = 0 := by
  rw [finiteL2_apply, ite_eq_right hx]

/-- **The norm of `finiteL2`**: `‖finiteL2 d T c‖² = Σ_{x ∈ T} |c x|²`. -/
theorem norm_finiteL2_sq (d : ℕ) (T : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ) :
    ‖finiteL2 d T c‖ ^ 2 = ∑ x ∈ T, ‖c x‖ ^ 2 := by
  have h := lp.norm_sum_single (p := 2) (E := fun _ : Fin d → ℤ => ℂ) (by norm_num) c T
  rw [finiteL2]
  simpa using h

/-- `T = ∅`: `finiteL2` is `0` (the zero candidate). -/
theorem finiteL2_empty (d : ℕ) (c : (Fin d → ℤ) → ℂ) : finiteL2 d ∅ c = 0 := by
  simp [finiteL2]

/-- One site: `finiteL2 d {y} c = c(y) δ_y`. -/
theorem finiteL2_singleton (d : ℕ) (y : Fin d → ℤ) (c : (Fin d → ℤ) → ℂ) :
    finiteL2 d {y} c = lp.single 2 y (c y) := by
  simp [finiteL2]

/-- `finiteL2` of the unit function at `y ∈ T` is `δ_y`. -/
theorem finiteL2_siteDelta (d : ℕ) (T : Finset (Fin d → ℤ)) (y : Fin d → ℤ) (hy : y ∈ T) :
    finiteL2 d T (siteDelta d y) = lp.single 2 y 1 := by
  refine lp.ext (funext fun x => ?_)
  rw [finiteL2_apply, lp.single_apply, siteDelta, Pi.single_apply]
  by_cases hx : x = y
  · rw [hx, ite_eq_left hy]
  · simp [hx]

/-- `finiteL2 d T a − finiteL2 d T b = finiteL2 d T (a − b)`. -/
theorem finiteL2_sub (d : ℕ) (T : Finset (Fin d → ℤ)) (a b : (Fin d → ℤ) → ℂ) :
    finiteL2 d T a - finiteL2 d T b = finiteL2 d T (fun x => a x - b x) := by
  refine lp.ext (funext fun x => ?_)
  rw [lp.coeFn_sub, Pi.sub_apply, finiteL2_apply, finiteL2_apply, finiteL2_apply]
  split_ifs <;> simp

/-- **One coordinate bounds the norm**: `|A(x) − V(x)| ≤ ‖A − finiteL2 d T c‖`, `V = c` on `T` and `0` outside. -/
theorem coord_le (d : ℕ) (A : LatticeL2 d) (T : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ) (x : Fin d → ℤ) :
    ‖A x - (if x ∈ T then c x else 0)‖ ≤ ‖A - finiteL2 d T c‖ := by
  have h := lp.norm_apply_le_norm (p := 2) (by norm_num) (A - finiteL2 d T c) x
  rwa [lp.coeFn_sub, Pi.sub_apply, finiteL2_apply] at h

/-- `√B < A` when `B < A²`, `A > 0` (also for `B < 0`, where Lean's root is `0`). -/
theorem sqrt_lt_of_lt_sq {A B : ℝ} (hA : 0 < A) (hB : B < A ^ 2) : Real.sqrt B < A :=
  (Real.sqrt_lt' hA).2 hB

/-- `S = ∅`: `resSupport = T`. -/
theorem resSupport_empty (d : ℕ) (T : Finset (Fin d → ℤ)) : resSupport d ∅ T = T := by
  simp [resSupport]

/-- `T = ∅`: `resSupport = ∅`, every `S`. -/
theorem resSupport_empty_cand (d : ℕ) (S : Finset (Fin d → ℤ)) : resSupport d S ∅ = ∅ := by
  simp [resSupport]

/-- `T ⊆ resSupport`, and `T + S ⊆ resSupport`. -/
theorem subset_resSupport (d : ℕ) (S T : Finset (Fin d → ℤ)) :
    T ⊆ resSupport d S T ∧ ∀ x ∈ T, ∀ z ∈ S, x + z ∈ resSupport d S T :=
  ⟨Finset.subset_union_left, fun _ hx _ hz => Finset.mem_union_right _ (Finset.mem_image₂_of_mem hx hz)⟩

/-- `resSupport` on closed data: `d = 0`; `d = 1`, `S = {e, −e}`, one site and three sites; the complex stencil
`{e, −e, 0}` at two sites; `d = 2`, the triangular offsets at `(1, 2)` and the range-2 offsets at `(0, 0)`. -/
theorem resSupport_values :
    resSupport 0 {0} {0} = {0} ∧
    resSupport 1 pmS {![0]} = {![-1], ![0], ![1]} ∧
    resSupport 1 pmS {![-1], ![0], ![1]} = {![-2], ![-1], ![0], ![1], ![2]} ∧
    resSupport 1 hermS1 {![2], ![-3]} = {![-4], ![-3], ![-2], ![1], ![2], ![3]} ∧
    resSupport 2 triS {![1, 2]} = {![1, 2], ![2, 2], ![0, 2], ![1, 3], ![1, 1], ![2, 3], ![0, 1]} ∧
    resSupport 2 rangeTwoS {0} = {![0, 0], ![2, 1], ![-2, -1], ![1, -2], ![-1, 2]} := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-- **`polyPairing` is conjugate-linear in its first argument**: a scalar comes out conjugated. -/
theorem polyPairing_smul_left (d : ℕ) (P : Finset (Fin d → ℤ)) (M N : ℕ) (c : ℂ) (a b : ℕ → (Fin d → ℤ) → ℂ) :
    polyPairing d P M N (fun j x => c * a j x) b = (starRingEnd ℂ) c * polyPairing d P M N a b := by
  rw [polyPairing, polyPairing, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← mul_div_assoc, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun x _ => by rw [map_mul, mul_assoc]

/-- **`polyPairing` is linear in its second argument.** -/
theorem polyPairing_smul_right (d : ℕ) (P : Finset (Fin d → ℤ)) (M N : ℕ) (c : ℂ) (a b : ℕ → (Fin d → ℤ) → ℂ) :
    polyPairing d P M N a (fun k x => c * b k x) = c * polyPairing d P M N a b := by
  rw [polyPairing, polyPairing, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← mul_div_assoc, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun x _ => by rw [mul_left_comm]

/-- `P = ∅`: the pairing is `0`. -/
theorem polyPairing_empty (d : ℕ) (M N : ℕ) (a b : ℕ → (Fin d → ℤ) → ℂ) : polyPairing d ∅ M N a b = 0 := by
  simp [polyPairing]

/-! ### `resCoeff`: general algebra of the definition -/

/-- `H` is linear: a scalar comes out of `hopApply`. -/
theorem hopApply_smul (d : ℕ) (S : Finset (Fin d → ℤ)) (h g : (Fin d → ℤ) → ℂ) (c : ℂ) (x : Fin d → ℤ) :
    hopApply d S h (fun y => c * g y) x = c * hopApply d S h g x := by
  simp only [hopApply, Finset.mul_sum, mul_left_comm]

/-- `S = ∅`: `r_j = (j + 1) v_{j+1}` for `j < N` and `r_j = 0` for `j ≥ N`. -/
theorem resCoeff_empty (d : ℕ) (h : (Fin d → ℤ) → ℂ) (t : ℝ) (N : ℕ) (v : ℕ → (Fin d → ℤ) → ℂ) (j : ℕ)
    (x : Fin d → ℤ) : resCoeff d ∅ h t N v j x = if j < N then ((j : ℂ) + 1) * v (j + 1) x else 0 := by
  simp [resCoeff, hopApply]

/-- `t = 0`: `r_j = (j + 1) v_{j+1}` for `j < N` and `r_j = 0` for `j ≥ N`, every `S`, `h`. -/
theorem resCoeff_time_zero (d : ℕ) (S : Finset (Fin d → ℤ)) (h : (Fin d → ℤ) → ℂ) (N : ℕ)
    (v : ℕ → (Fin d → ℤ) → ℂ) (j : ℕ) (x : Fin d → ℤ) :
    resCoeff d S h 0 N v j x = if j < N then ((j : ℂ) + 1) * v (j + 1) x else 0 := by
  simp [resCoeff]

/-- The exact Taylor candidate `v_j = (it)^j H^j g/j!` for `j ≤ N`, `0` beyond (the support hypothesis of the
statements quantifies over every `j`, so the list is cut at `N`). -/
noncomputable def taylorCand (d : ℕ) (S : Finset (Fin d → ℤ)) (h g : (Fin d → ℤ) → ℂ) (t : ℝ) (N : ℕ) (j : ℕ)
    (x : Fin d → ℤ) : ℂ :=
  if j ≤ N then (Complex.I * t) ^ j / (j.factorial : ℂ) * (hopApply d S h)^[j] g x else 0

/-- **The residual of the exact Taylor candidate, below the top**: `r_j = 0` for `j < N` (every `d`, `S`, `h`, `g`,
`t`, `N`; no Hermitian hypothesis). -/
theorem resCoeff_taylor_lt (d : ℕ) (S : Finset (Fin d → ℤ)) (h g : (Fin d → ℤ) → ℂ) (t : ℝ) (N j : ℕ) (hj : j < N)
    (x : Fin d → ℤ) : resCoeff d S h t N (taylorCand d S h g t N) j x = 0 := by
  have e : taylorCand d S h g t N j = fun y => (Complex.I * t) ^ j / (j.factorial : ℂ) * (hopApply d S h)^[j] g y :=
    funext fun y => by rw [taylorCand, ite_eq_left hj.le]
  rw [resCoeff, ite_eq_left hj, e, hopApply_smul, taylorCand, ite_eq_left (Nat.succ_le_of_lt hj),
    Function.iterate_succ_apply',
    Nat.factorial_succ]
  have hf : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero j)
  have hj1 : (j : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero j
  push_cast
  field_simp
  ring

/-- **The residual of the exact Taylor candidate, at the top**: `r_N = −(it)^{N+1} H^{N+1} g/N!`. -/
theorem resCoeff_taylor_top (d : ℕ) (S : Finset (Fin d → ℤ)) (h g : (Fin d → ℤ) → ℂ) (t : ℝ) (N : ℕ)
    (x : Fin d → ℤ) : resCoeff d S h t N (taylorCand d S h g t N) N x =
      -((Complex.I * t) ^ (N + 1) / (N.factorial : ℂ) * (hopApply d S h)^[N + 1] g x) := by
  have e : taylorCand d S h g t N N = fun y => (Complex.I * t) ^ N / (N.factorial : ℂ) * (hopApply d S h)^[N] g y :=
    funext fun y => by rw [taylorCand, ite_eq_left le_rfl]
  rw [resCoeff, ite_eq_right (lt_irrefl N), e, hopApply_smul, Function.iterate_succ_apply']
  ring

/-! ### Two-site data in `d = 1` (`T = {2, −3}`), used with `S = ∅` (where every solution is constant) and at `t = 0` -/

/-- The candidate's sites `T = {2, −3}` in `ℤ`. -/
def twoT : Finset (Fin 1 → ℤ) := {![2], ![-3]}

/-- The dual candidate's sites `T′ = {2, 5}` in `ℤ` (one site shared with `T`). -/
def twoT' : Finset (Fin 1 → ℤ) := {![2], ![5]}

/-- The function with value `a` at the site `2`, `b` at the site `−3` and `0` elsewhere. -/
noncomputable def twoSite (a b : ℂ) (x : Fin 1 → ℤ) : ℂ := if x = ![2] then a else if x = ![-3] then b else 0

/-- The function with value `a` at the site `2`, `b` at the site `5` and `0` elsewhere. -/
noncomputable def twoSite' (a b : ℂ) (x : Fin 1 → ℤ) : ℂ := if x = ![2] then a else if x = ![5] then b else 0

/-- The coefficient list `c₀, c₁, c₂, 0, 0, …`. -/
noncomputable def seq3 (c₀ c₁ c₂ : ℂ) (j : ℕ) : ℂ := if j = 0 then c₀ else if j = 1 then c₁ else if j = 2 then c₂ else 0

theorem twoSite_A (a b : ℂ) : twoSite a b ![2] = a := by simp [twoSite]

theorem twoSite_B (a b : ℂ) : twoSite a b ![-3] = b := by
  simp [twoSite, show (![-3] : Fin 1 → ℤ) ≠ ![2] by decide]

theorem twoSite_C (a b : ℂ) : twoSite a b ![5] = 0 := by
  simp [twoSite, show (![5] : Fin 1 → ℤ) ≠ ![2] by decide, show (![5] : Fin 1 → ℤ) ≠ ![-3] by decide]

theorem twoSite'_A (a b : ℂ) : twoSite' a b ![2] = a := by simp [twoSite']

theorem twoSite'_C (a b : ℂ) : twoSite' a b ![5] = b := by
  simp [twoSite', show (![5] : Fin 1 → ℤ) ≠ ![2] by decide]

theorem twoSite'_B (a b : ℂ) : twoSite' a b ![-3] = 0 := by
  simp [twoSite', show (![-3] : Fin 1 → ℤ) ≠ ![2] by decide, show (![-3] : Fin 1 → ℤ) ≠ ![5] by decide]

/-- `twoSite` vanishes outside `T`. -/
theorem twoSite_supp (a b : ℕ → ℂ) : ∀ (j : ℕ) (x : Fin 1 → ℤ), x ∉ twoT → twoSite (a j) (b j) x = 0 := by
  intro j x hx
  simp only [twoT, Finset.mem_insert, Finset.mem_singleton, not_or] at hx
  simp [twoSite, hx.1, hx.2]

/-- `twoSite'` vanishes outside `T′`. -/
theorem twoSite'_supp (a b : ℕ → ℂ) : ∀ (j : ℕ) (x : Fin 1 → ℤ), x ∉ twoT' → twoSite' (a j) (b j) x = 0 := by
  intro j x hx
  simp only [twoT', Finset.mem_insert, Finset.mem_singleton, not_or] at hx
  simp [twoSite', hx.1, hx.2]

theorem sum_twoT (F : (Fin 1 → ℤ) → ℂ) : ∑ x ∈ twoT, F x = F ![2] + F ![-3] := by
  rw [twoT, Finset.sum_pair (by decide)]

theorem sum_twoT' (F : (Fin 1 → ℤ) → ℂ) : ∑ x ∈ twoT', F x = F ![2] + F ![5] := by
  rw [twoT', Finset.sum_pair (by decide)]

theorem sum_twoT_real (F : (Fin 1 → ℤ) → ℝ) : ∑ x ∈ twoT, F x = F ![2] + F ![-3] := by
  rw [twoT, Finset.sum_pair (by decide)]

/-- `T′ ∪ T = {2, 5, −3}`: the sum over the union. -/
theorem sum_twoT'_union (F : (Fin 1 → ℤ) → ℂ) : ∑ x ∈ twoT' ∪ twoT, F x = F ![2] + F ![5] + F ![-3] := by
  rw [show twoT' ∪ twoT = {![2], ![5], ![-3]} by decide, Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
  ring

/-- `|3 + 4i| = 5`. -/
theorem norm_three_four : ‖(3 : ℂ) + 4 * Complex.I‖ = 5 := by
  rw [show (3 : ℂ) + 4 * Complex.I = ((3 : ℝ) : ℂ) + ((4 : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_add_mul_I, show (3 : ℝ) ^ 2 + 4 ^ 2 = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- The linear candidate (`N = 1`): `v_0 = (2 − i, −1 + 2i)`, `v_1 = c = (3 + 4i, i/3)` on the sites `(2, −3)`;
entries beyond `N` are `0`. -/
noncomputable def candL : ℕ → (Fin 1 → ℤ) → ℂ := fun j =>
  twoSite (seq3 (2 - Complex.I) (3 + 4 * Complex.I) 0 j) (seq3 (-1 + 2 * Complex.I) (Complex.I / 3) 0 j)

/-- The quadratic candidate (`N = 2`) `v_0 + s c − (s²/2) c`, whose residual `(1 − σ) c` is largest at the start of
the cell. -/
noncomputable def candQ : ℕ → (Fin 1 → ℤ) → ℂ := fun j =>
  twoSite (seq3 (2 - Complex.I) (3 + 4 * Complex.I) (-(3 + 4 * Complex.I) / 2) j)
    (seq3 (-1 + 2 * Complex.I) (Complex.I / 3) (-(Complex.I / 3) / 2) j)

/-- The quadratic candidate (`N = 2`) `v_0 + s c − (s²/4) c`, whose residual `(1 − σ/2) c` keeps one direction. -/
noncomputable def candR : ℕ → (Fin 1 → ℤ) → ℂ := fun j =>
  twoSite (seq3 (2 - Complex.I) (3 + 4 * Complex.I) (-(3 + 4 * Complex.I) / 4) j)
    (seq3 (-1 + 2 * Complex.I) (Complex.I / 3) (-(Complex.I / 3) / 4) j)

/-- The datum `f = v_0 = (2 − i, −1 + 2i)` on the sites `(2, −3)` (not a unit datum). -/
noncomputable def dataF : LatticeL2 1 := finiteL2 1 twoT (twoSite (2 - Complex.I) (-1 + 2 * Complex.I))

theorem candL_supp : ∀ (j : ℕ) (x : Fin 1 → ℤ), x ∉ twoT → candL j x = 0 := twoSite_supp _ _

theorem candQ_supp : ∀ (j : ℕ) (x : Fin 1 → ℤ), x ∉ twoT → candQ j x = 0 := twoSite_supp _ _

theorem candR_supp : ∀ (j : ℕ) (x : Fin 1 → ℤ), x ∉ twoT → candR j x = 0 := twoSite_supp _ _

/-- `‖dataF‖² = |2 − i|² + |−1 + 2i|² = 10`. -/
theorem norm_dataF_sq : ‖dataF‖ ^ 2 = 10 := by
  rw [dataF, norm_finiteL2_sq, sum_twoT_real, twoSite_A, twoSite_B, Complex.sq_norm, Complex.sq_norm]
  simp [Complex.normSq_apply]
  norm_num

/-- **One coordinate of the error for a datum on `T`**: `|a − V(2)| ≤ ‖f − finiteL2 T V‖` for `f = (a, b)`. -/
theorem two_coord (a b : ℂ) (c : (Fin 1 → ℤ) → ℂ) :
    ‖a - c ![2]‖ ≤ ‖finiteL2 1 twoT (twoSite a b) - finiteL2 1 twoT c‖ := by
  have h := coord_le 1 (finiteL2 1 twoT (twoSite a b)) twoT c ![2]
  rwa [finiteL2_apply, ite_eq_left (show (![2] : Fin 1 → ℤ) ∈ twoT by decide), twoSite_A] at h

/-- `S = ∅`: the constant curve solves the equation, every datum and hopping. -/
theorem const_solution_empty (d : ℕ) (h : (Fin d → ℤ) → ℂ) (f : LatticeL2 d) :
    IsFiniteRangeSolution d ∅ h f (fun _ => f) :=
  const_solution d ∅ h (fun _ hz => absurd hz (Finset.notMem_empty _)) f

/-- **Residual energies with `S = ∅`** (`r_j = (j + 1) v_{j+1}`, times `t = 7` and `t = −5` do not enter):
`E(candL, N = 1) = |c|² = 226/9`; `E(candQ, N = 2) = |c|² ∫₀¹ (1 − σ)² dσ = 226/27`;
`E(candR, N = 2) = |c|² ∫₀¹ (1 − σ/2)² dσ = 791/54`; and `candL` read with `N = 0` has `E = 0`. -/
theorem resEnergy_empty_values :
    resEnergy 1 ∅ hermH1 7 1 twoT candL = 226 / 9 ∧ resEnergy 1 ∅ hermH1 7 2 twoT candQ = 226 / 27 ∧
      resEnergy 1 ∅ hermH1 (-5) 2 twoT candR = 791 / 54 ∧ resEnergy 1 ∅ hermH1 7 0 twoT candL = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [resEnergy, polyPairing, resCoeff, resSupport, hopApply, sum_twoT, Finset.sum_range_succ, candL, twoSite_A,
      twoSite_B, seq3, map_ofNat, Complex.div_ofNat_re, Complex.div_ofNat_im]
    norm_num
  · simp [resEnergy, polyPairing, resCoeff, resSupport, hopApply, sum_twoT, Finset.sum_range_succ, candQ, twoSite_A,
      twoSite_B, seq3, map_ofNat, Complex.div_ofNat_re, Complex.div_ofNat_im]
    norm_num
  · simp [resEnergy, polyPairing, resCoeff, resSupport, hopApply, sum_twoT, Finset.sum_range_succ, candR, twoSite_A,
      twoSite_B, seq3, map_ofNat, Complex.div_ofNat_re, Complex.div_ofNat_im]
    norm_num
  · simp [resEnergy, polyPairing, resCoeff, resSupport, hopApply]

/-- The six sites of `T ∪ (T + S)` for `T = {2, −3}` and the complex stencil `S = {e, −e, 0}`. -/
theorem sum_resSupport_herm1 (F : (Fin 1 → ℤ) → ℂ) : ∑ x ∈ resSupport 1 hermS1 twoT, F x =
    F ![-4] + F ![-3] + F ![-2] + F ![1] + F ![2] + F ![3] := by
  rw [show resSupport 1 hermS1 twoT = {![-4], ![-3], ![-2], ![1], ![2], ![3]} by decide,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
  ring

/-- `twoSite` at the four exterior sites of `T + S`. -/
theorem twoSite_exterior (a b : ℂ) :
    twoSite a b ![-4] = 0 ∧ twoSite a b ![-2] = 0 ∧ twoSite a b ![1] = 0 ∧ twoSite a b ![3] = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [twoSite, ite_eq_right (by decide), ite_eq_right (by decide)]

/-- **Residual energy at `t = 0`** on the complex stencil `{e, −e, 0}` (`S ≠ ∅`, but `r_j = (j + 1) v_{j+1}`):
`E(candQ, N = 2) = 226/27`, as with `S = ∅`. -/
theorem resEnergy_time_zero_herm1 : resEnergy 1 hermS1 hermH1 0 2 twoT candQ = 226 / 27 := by
  simp [resEnergy, polyPairing, resCoeff, sum_resSupport_herm1, Finset.sum_range_succ, candQ, twoSite_A,
    twoSite_B, twoSite_exterior, seq3, map_ofNat, Complex.div_ofNat_re, Complex.div_ofNat_im]
  norm_num

/-- **Bernstein coefficients for `N = 2`** on closed data (`S = ∅`, `candR`): `b_0 = r_0 = c`,
`b_1 = r_0 + r_1/2 = (3/4) c`, `b_2 = r_0 + r_1 + r_2 = c/2`, at the site `2` where `c = 3 + 4i`; and their squared
`ℓ²` norms `226/9`, `113/8`, `113/18`. -/
theorem resBernstein_values :
    resBernstein 1 ∅ hermH1 (-5) 2 candR 0 ![2] = 3 + 4 * Complex.I ∧
    resBernstein 1 ∅ hermH1 (-5) 2 candR 1 ![2] = 3 / 4 * (3 + 4 * Complex.I) ∧
    resBernstein 1 ∅ hermH1 (-5) 2 candR 2 ![2] = (3 + 4 * Complex.I) / 2 ∧
    ∑ x ∈ resSupport 1 ∅ twoT, ‖resBernstein 1 ∅ hermH1 (-5) 2 candR 0 x‖ ^ 2 = 226 / 9 ∧
    ∑ x ∈ resSupport 1 ∅ twoT, ‖resBernstein 1 ∅ hermH1 (-5) 2 candR 1 x‖ ^ 2 = 113 / 8 ∧
    ∑ x ∈ resSupport 1 ∅ twoT, ‖resBernstein 1 ∅ hermH1 (-5) 2 candR 2 x‖ ^ 2 = 113 / 18 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [resBernstein, resCoeff, hopApply, candR, twoSite_A, seq3]
  · simp [resBernstein, resCoeff, hopApply, Finset.sum_range_succ, candR, twoSite_A, seq3]
    ring
  · simp [resBernstein, resCoeff, hopApply, Finset.sum_range_succ, candR, twoSite_A, seq3]
    ring
  · simp [resSupport, sum_twoT_real, resBernstein, resCoeff, hopApply, candR, twoSite_A,
      twoSite_B, seq3, Complex.sq_norm, Complex.normSq_apply]
    norm_num
  · simp [resSupport, sum_twoT_real, resBernstein, resCoeff, hopApply, Finset.sum_range_succ, candR, twoSite_A,
      twoSite_B, seq3, Complex.sq_norm, Complex.normSq_apply, Complex.div_ofNat_re, Complex.div_ofNat_im]
    norm_num
  · simp [resSupport, sum_twoT_real, resBernstein, resCoeff, hopApply, Finset.sum_range_succ, candR, twoSite_A,
      twoSite_B, seq3, Complex.sq_norm, Complex.normSq_apply, Complex.div_ofNat_re, Complex.div_ofNat_im]
    norm_num

/-- **`polyPairing` on closed data** (`M = 0`, `N = 1`, the sites `{2, 5, −3}`): with `a_0 = (1 + 2i, 3)` on `(2, 5)`
and `b = candL`, `⟨a_0, b_0⟩ + ⟨a_0, b_1⟩/2 = conj(1 + 2i) ((2 − i) + (3 + 4i)/2) = 11/2 − 6i`. Multiplying `a` by
`i` multiplies the value by `−i` (conjugate-linear; a bilinear pairing would give `+i`), and the pairing with the
arguments exchanged is the conjugate `11/2 + 6i`. -/
theorem polyPairing_values :
    polyPairing 1 (twoT' ∪ twoT) 0 1 (fun j => twoSite' (seq3 (1 + 2 * Complex.I) 0 0 j) (seq3 3 0 0 j)) candL =
      11 / 2 - 6 * Complex.I ∧
    polyPairing 1 (twoT' ∪ twoT) 0 1
        (fun j x => Complex.I * twoSite' (seq3 (1 + 2 * Complex.I) 0 0 j) (seq3 3 0 0 j) x) candL =
      -Complex.I * (11 / 2 - 6 * Complex.I) ∧
    polyPairing 1 (twoT' ∪ twoT) 1 0 candL (fun j => twoSite' (seq3 (1 + 2 * Complex.I) 0 0 j) (seq3 3 0 0 j)) =
      11 / 2 + 6 * Complex.I := by
  refine ⟨?_, ?_, ?_⟩
  · simp [polyPairing, sum_twoT'_union, Finset.sum_range_succ, candL, twoSite_A, twoSite_B, twoSite_C, twoSite'_A,
      twoSite'_B, twoSite'_C, seq3, map_ofNat, Complex.ext_iff]
    norm_num
  · rw [polyPairing_smul_left]
    simp [polyPairing, sum_twoT'_union, Finset.sum_range_succ, candL, twoSite_A, twoSite_B, twoSite_C, twoSite'_A,
      twoSite'_B, twoSite'_C, seq3, map_ofNat, Complex.ext_iff]
    norm_num
  · simp [polyPairing, sum_twoT'_union, Finset.sum_range_succ, candL, twoSite_A, twoSite_B, twoSite_C, twoSite'_A,
      twoSite'_B, twoSite'_C, seq3, map_ofNat, Complex.ext_iff]
    norm_num

/-! ### One site (`d = 0`, `S = {0}`): explicit solutions `e^{i h(0) t} f` (batch PRP's `expSol`) -/

/-- `d = 0`: every function vanishes outside `{0}` (there is no other site). -/
theorem dim0_supp (v : ℕ → (Fin 0 → ℤ) → ℂ) :
    ∀ (j : ℕ) (x : Fin 0 → ℤ), x ∉ ({0} : Finset (Fin 0 → ℤ)) → v j x = 0 :=
  fun _ x hx => absurd (Finset.mem_singleton.2 (Subsingleton.elim x 0)) hx

/-- `d = 0`: the error at the one site, candidate on `T = {0}`. -/
theorem dim0_coord (A : LatticeL2 0) (c : (Fin 0 → ℤ) → ℂ) : ‖A 0 - c 0‖ ≤ ‖A - finiteL2 0 {0} c‖ := by
  simpa using coord_le 0 A {0} c 0

/-- `d = 0`: the mismatch `‖a δ_0 − v_0‖ = |a − v_0(0)|`. -/
theorem dim0_mismatch (a : ℂ) (c : (Fin 0 → ℤ) → ℂ) :
    ‖(lp.single 2 0 a : LatticeL2 0) - finiteL2 0 {0} c‖ = ‖a - c 0‖ := by
  rw [finiteL2_singleton, ← lp.single_sub, lp.norm_single (by norm_num)]

/-- `d = 0`: the solution with datum `a δ_0` at its site. -/
theorem expSol_single (h : (Fin 0 → ℤ) → ℂ) (a : ℂ) (t : ℝ) :
    (expSol h (lp.single 2 0 a) t : (Fin 0 → ℤ) → ℂ) 0 = Complex.exp (Complex.I * h 0 * t) * a := by
  rw [expSol_apply, lp.single_apply, Pi.single_eq_same]

/-- The real hopping `h(0) = 1` on one site (Hermitian). -/
noncomputable def oneH0 (_ : Fin 0 → ℤ) : ℂ := 1

theorem isHermitian_oneH0 : IsHermitianHopping 0 {0} oneH0 := by
  have h := isHermitian_dim0 1
  rwa [show (fun _ : Fin 0 → ℤ => ((1 : ℝ) : ℂ)) = oneH0 from funext fun _ => Complex.ofReal_one] at h

/-- The candidate with coefficients `c_j` at the one site of `ℤ⁰`. -/
def dimCand (c : ℕ → ℂ) (j : ℕ) (_ : Fin 0 → ℤ) : ℂ := c j

/-- `d = 0`: `T ∪ (T + S) = {0}`. -/
theorem resSupport_dim0 : resSupport 0 {0} {0} = {0} := by decide

/-- `Re(conj(z) z) = |z|²`. -/
theorem re_conj_mul_self (z : ℂ) : ((starRingEnd ℂ) z * z).re = ‖z‖ ^ 2 := by
  rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

/-- **Residual energies on one site**, `h(0) = 1`, every real `t` and complex `a`: the constant candidate `a`
(`N = 0`) has `E = t² |a|²`; the exact Taylor candidate of order `2`, `a (1 + it − t²/2)`, has
`E = |r_2|²/5 = t⁶ |a|²/20`; the same list read with `N = 1` (order `1`) has `E = t⁴ |a|²/3`. -/
theorem resEnergy_dim0_values (a : ℂ) (t : ℝ) :
    resEnergy 0 {0} oneH0 t 0 {0} (dimCand (seq3 a 0 0)) = t ^ 2 * ‖a‖ ^ 2 ∧
    resEnergy 0 {0} oneH0 t 2 {0} (dimCand (seq3 a (Complex.I * t * a) (((-(t ^ 2) / 2 : ℝ) : ℂ) * a))) =
      t ^ 6 * ‖a‖ ^ 2 / 20 ∧
    resEnergy 0 {0} oneH0 t 1 {0} (dimCand (seq3 a (Complex.I * t * a) (((-(t ^ 2) / 2 : ℝ) : ℂ) * a))) =
      t ^ 4 * ‖a‖ ^ 2 / 3 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [resEnergy, resSupport_dim0]
    simp [polyPairing, resCoeff, hopApply, dimCand, seq3, oneH0, Complex.sq_norm, Complex.normSq_apply]
    ring
  · rw [resEnergy, resSupport_dim0]
    norm_num [polyPairing, resCoeff, hopApply, Finset.sum_range_succ, dimCand, seq3, oneH0, Complex.sq_norm,
      Complex.normSq_apply, Complex.div_ofNat_re, Complex.div_ofNat_im, ← Complex.ofReal_pow, map_ofNat,
      Complex.inv_re, Complex.inv_im, Complex.normSq_ofNat]
    ring
  · rw [resEnergy, resSupport_dim0]
    norm_num [polyPairing, resCoeff, hopApply, Finset.sum_range_succ, dimCand, seq3, oneH0, Complex.sq_norm,
      Complex.normSq_apply, Complex.div_ofNat_re, Complex.div_ofNat_im, ← Complex.ofReal_pow, map_ofNat,
      Complex.inv_re, Complex.inv_im, Complex.normSq_ofNat]
    ring

/-- **RES-G on one site, the Taylor candidate of order `2`** (`h(0) = 1`, datum `a δ_0`, every real `t` and complex
`a`, `s = 1`): `|e^{it} a − a (1 + it − t²/2)| ≤ √(t⁶ |a|²/20)`; the true error is `≈ |t|³ |a|/6`, so the bound is
within the factor `6/√20 ≈ 1.34`. -/
theorem gram_dim0_taylor2 (hG : ResidualGramStatement) (a : ℂ) (t : ℝ) :
    ‖Complex.exp (Complex.I * t) * a - (a + Complex.I * t * a + ((-(t ^ 2) / 2 : ℝ) : ℂ) * a)‖ ≤
      Real.sqrt (t ^ 6 * ‖a‖ ^ 2 / 20) := by
  have h := (dim0_coord _ _).trans (hG 0 {0} oneH0 isHermitian_oneH0 (lp.single 2 0 a) _
    (expSol_solution oneH0 (lp.single 2 0 a)) t 2 {0}
    (dimCand (seq3 a (Complex.I * t * a) (((-(t ^ 2) / 2 : ℝ) : ℂ) * a)))
    (dim0_supp _) 1 zero_le_one le_rfl)
  rw [dim0_mismatch, (resEnergy_dim0_values a t).2.1, expSol_single] at h
  simpa [Finset.sum_range_succ, dimCand, seq3, oneH0, add_assoc] using h

/-- **RES-G on one site inside the cell**: the same data read with `N = 1` at `s = 1/2` (an interior `s`, the
candidate `a (1 + s i t)` at the time `s t`): `|e^{it/2} a − a (1 + it/2)| ≤ √((1/2) t⁴ |a|²/3)`. -/
theorem gram_dim0_interior (hG : ResidualGramStatement) (a : ℂ) (t : ℝ) :
    ‖Complex.exp (Complex.I * (1 / 2 * t : ℝ)) * a - (a + 1 / 2 * (Complex.I * t * a))‖ ≤
      Real.sqrt (1 / 2 * (t ^ 4 * ‖a‖ ^ 2 / 3)) := by
  have h := (dim0_coord _ _).trans (hG 0 {0} oneH0 isHermitian_oneH0 (lp.single 2 0 a) _
    (expSol_solution oneH0 (lp.single 2 0 a)) t 1 {0}
    (dimCand (seq3 a (Complex.I * t * a) (((-(t ^ 2) / 2 : ℝ) : ℂ) * a)))
    (dim0_supp _) (1 / 2) (by norm_num) (by norm_num))
  rw [dim0_mismatch, (resEnergy_dim0_values a t).2.2, expSol_single] at h
  simpa [Finset.sum_range_succ, dimCand, seq3, oneH0] using h

/-! ### The unit datum `δ_0` and the constant candidate, every `d`, `S`, `h` -/

/-- `T = {0}`: `T ∪ (T + S) = {0} ∪ S`. -/
theorem resSupport_origin (d : ℕ) (S : Finset (Fin d → ℤ)) : resSupport d S {0} = insert 0 S := by
  simp [resSupport]

/-- **The residual of the constant candidate `δ_0`** (`N = 0`): `r_0 = −i t H δ_0`, that is `−i t h(x)` at `x ∈ S` and
`0` elsewhere; it lives on `S`, outside `T = {0}` unless `0 ∈ S`. -/
theorem resCoeff_delta0 (d : ℕ) (S : Finset (Fin d → ℤ)) (h : (Fin d → ℤ) → ℂ) (t : ℝ) (x : Fin d → ℤ) :
    resCoeff d S h t 0 (fun _ => siteDelta d 0) 0 x = -(Complex.I * t * (if x ∈ S then h x else 0)) := by
  rw [resCoeff, ite_eq_right (lt_irrefl 0), siteDelta_zero_eq, hopApply_delta0, zero_sub]

/-- **The residual energy of the constant candidate `δ_0`** (`N = 0`, `T = {0}`): `E = t² Σ_{z ∈ S} |h(z)|²`, every
`d`, `S`, `h`, `t`. For `S = {e, −e}`, `h = 1` this is the `2 t²` of the prose (item 2). -/
theorem resEnergy_delta0 (d : ℕ) (S : Finset (Fin d → ℤ)) (h : (Fin d → ℤ) → ℂ) (t : ℝ) :
    resEnergy d S h t 0 {0} (fun _ => siteDelta d 0) = t ^ 2 * ∑ z ∈ S, ‖h z‖ ^ 2 := by
  rw [resEnergy, polyPairing]
  simp only [zero_add, Finset.range_one, Finset.sum_singleton, Nat.cast_one, div_one, resCoeff_delta0,
    Complex.re_sum, re_conj_mul_self, norm_neg, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_eq_abs, mul_pow, sq_abs]
  rw [← Finset.mul_sum, resSupport_origin]
  congr 1
  have e : ∀ x ∈ insert 0 S, x ∉ S → ‖(if x ∈ S then h x else 0)‖ ^ 2 = 0 := fun x _ hx => by simp [hx]
  rw [← Finset.sum_subset (Finset.subset_insert 0 S) e]
  exact Finset.sum_congr rfl fun x hx => by rw [ite_eq_left hx]

/-- **The interior-only energy of the same candidate** (the sum over `T = {0}` in place of `T ∪ (T + S)`) is
`t² |h(0)|²` when `0 ∈ S` and `0` otherwise: for `S = {e, −e}` it is `0` and would claim `u(t) = δ_0`. -/
theorem interior_energy_delta0 (d : ℕ) (S : Finset (Fin d → ℤ)) (h : (Fin d → ℤ) → ℂ) (t : ℝ)
    (h0 : (0 : Fin d → ℤ) ∉ S) :
    (polyPairing d {0} 0 0 (resCoeff d S h t 0 (fun _ => siteDelta d 0))
      (resCoeff d S h t 0 (fun _ => siteDelta d 0))).re = 0 := by
  simp [polyPairing, resCoeff_delta0, h0]

/-- **RES-G for the constant candidate `δ_0`**, every `d`, Hermitian `S`, `h`, real `t` and `s ∈ [0, 1]`:
`‖u(s t) − δ_0‖ ≤ √(s t² Σ_{z ∈ S} |h(z)|²)`. -/
theorem gram_delta0 (hG : ResidualGramStatement) (d : ℕ) (S : Finset (Fin d → ℤ)) (h : (Fin d → ℤ) → ℂ)
    (hh : IsHermitianHopping d S h) (u : ℝ → LatticeL2 d) (hu : IsFiniteRangeSolution d S h (lp.single 2 0 1) u)
    (t s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    ‖u (s * t) - lp.single 2 0 1‖ ≤ Real.sqrt (s * (t ^ 2 * ∑ z ∈ S, ‖h z‖ ^ 2)) := by
  have h1 := hG d S h hh _ u hu t 0 {0} (fun _ => siteDelta d 0)
    (fun _ x hx => siteDelta_of_ne d (by simpa using hx)) s hs0 hs1
  simp only [zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, one_mul] at h1
  rwa [finiteL2_siteDelta d {0} 0 (Finset.mem_singleton_self 0), sub_self, norm_zero, zero_add,
    resEnergy_delta0] at h1

/-- **RES-B for the constant candidate `δ_0`** (`N = 0`: `b_0 = r_0`):
`‖u(t) − δ_0‖ ≤ √(t² Σ_{z ∈ S} |h(z)|²)`, the same number as RES-G at `s = 1`. -/
theorem bernstein_delta0 (hB : ResidualBernsteinStatement) (d : ℕ) (S : Finset (Fin d → ℤ)) (h : (Fin d → ℤ) → ℂ)
    (hh : IsHermitianHopping d S h) (u : ℝ → LatticeL2 d) (hu : IsFiniteRangeSolution d S h (lp.single 2 0 1) u)
    (t : ℝ) : ‖u t - lp.single 2 0 1‖ ≤ Real.sqrt (t ^ 2 * ∑ z ∈ S, ‖h z‖ ^ 2) := by
  have h1 := hB d S h hh _ u hu t 0 {0} (fun _ => siteDelta d 0)
    (fun _ x hx => siteDelta_of_ne d (by simpa using hx))
  simp only [zero_add, Finset.range_one, Finset.sum_singleton, resBernstein, Nat.choose_self, Nat.cast_one,
    div_one, one_mul, resCoeff_delta0, norm_neg, norm_mul, Complex.norm_I, Complex.norm_real,
    Real.norm_eq_abs, mul_pow, sq_abs] at h1
  rw [finiteL2_siteDelta d {0} 0 (Finset.mem_singleton_self 0), sub_self, norm_zero, zero_add, ← Finset.mul_sum,
    resSupport_origin] at h1
  have e : ∀ x ∈ insert 0 S, x ∉ S → ‖(if x ∈ S then h x else 0)‖ ^ 2 = 0 := fun x _ hx => by simp [hx]
  rw [← Finset.sum_subset (Finset.subset_insert 0 S) e] at h1
  rwa [Finset.sum_congr rfl fun x hx => by rw [ite_eq_left hx], Nat.cast_zero, zero_add, div_one] at h1

/-- `Σ_{z ∈ S} |h(z)|² = 259/225` for the complex stencil `{e, −e, 0}`, `h(±e) = (1 ± 2i)/3`, `h(0) = 1/5`;
`= 222/49` for the range-2 stencil in `ℤ²`; `= 2` for `{e, −e}`, `h = 1`. -/
theorem sum_norm_sq_values : ∑ z ∈ hermS1, ‖hermH1 z‖ ^ 2 = 259 / 225 ∧
    ∑ z ∈ rangeTwoS, ‖rangeTwoH z‖ ^ 2 = 222 / 49 ∧ ∑ z ∈ pmS, ‖pmH z‖ ^ 2 = 2 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [hermS1, Finset.sum_insert (by simp [e1_ne_neg, latticeUnit_ne_zero]),
      Finset.sum_pair neg_e1_ne_zero, hermH1_e, hermH1_neg_e, hermH1_zero, norm_hermH1_e, norm_hermH1_neg_e]
    have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    norm_num [div_pow, h5]
  · rw [rangeTwoS, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
    simp [rangeTwoH,
      show (![-2, -1] : Fin 2 → ℤ) ≠ ![2, 1] by decide, show (![1, -2] : Fin 2 → ℤ) ≠ ![2, 1] by decide,
      show (![1, -2] : Fin 2 → ℤ) ≠ ![-2, -1] by decide, show (![-1, 2] : Fin 2 → ℤ) ≠ ![2, 1] by decide,
      show (![-1, 2] : Fin 2 → ℤ) ≠ ![-2, -1] by decide, show (![-1, 2] : Fin 2 → ℤ) ≠ ![1, -2] by decide]
    have h1 : ‖(2 : ℂ) + 3 * Complex.I‖ ^ 2 = 13 := by
      rw [Complex.sq_norm]
      simp [Complex.normSq_apply]
      norm_num
    have h2 : ‖(2 : ℂ) - 3 * Complex.I‖ ^ 2 = 13 := by
      rw [Complex.sq_norm]
      simp [Complex.normSq_apply]
      norm_num
    have h3 : ‖(1 : ℂ) + Complex.I‖ ^ 2 = 2 := by
      rw [Complex.sq_norm]
      simp [Complex.normSq_apply]
      norm_num
    have h4 : ‖(1 : ℂ) - Complex.I‖ ^ 2 = 2 := by
      rw [Complex.sq_norm]
      simp [Complex.normSq_apply]
      norm_num
    norm_num [div_pow, h1, h2, h3, h4]
  · rw [pmS, Finset.sum_pair e1_ne_neg]
    simp [pmH]
    norm_num

/-- **RES-G on the complex `d = 1` data and on the range-2 data in `ℤ²`**, constant candidate `δ_0`, every real `t`
(also `t < 0`) and `s ∈ [0, 1]`. -/
theorem gram_delta0_data (hG : ResidualGramStatement) (t s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    (∀ u : ℝ → LatticeL2 1, IsFiniteRangeSolution 1 hermS1 hermH1 (lp.single 2 0 1) u →
      ‖u (s * t) - lp.single 2 0 1‖ ≤ Real.sqrt (s * (t ^ 2 * (259 / 225)))) ∧
    (∀ u : ℝ → LatticeL2 2, IsFiniteRangeSolution 2 rangeTwoS rangeTwoH (lp.single 2 0 1) u →
      ‖u (s * t) - lp.single 2 0 1‖ ≤ Real.sqrt (s * (t ^ 2 * (222 / 49)))) := by
  refine ⟨fun u hu => ?_, fun u hu => ?_⟩
  · have h := gram_delta0 hG 1 hermS1 hermH1 isHermitian_herm1 u hu t s hs0 hs1
    rwa [sum_norm_sq_values.1] at h
  · have h := gram_delta0 hG 2 rangeTwoS rangeTwoH isHermitian_rangeTwo u hu t s hs0 hs1
    rwa [sum_norm_sq_values.2.1] at h

/-- The bound of `gram_delta0_data` beats the trivial `‖u(t) − δ_0‖ ≤ 2` (FRG-N): at `t = −1/4`, `s = 1` on the
complex data it is `< 3/10`. -/
theorem gram_delta0_nontrivial : Real.sqrt (1 * ((-1 / 4 : ℝ) ^ 2 * (259 / 225))) < 3 / 10 :=
  sqrt_lt_of_lt_sq (by norm_num) (by norm_num)

/-- **RES-G with the zero candidate** (`T = ∅`, any `N`): `‖u(s t)‖ ≤ ‖f‖`, every `d`, Hermitian `S`, `h`, datum
`f ∈ ℓ²`, real `t` and `s ∈ [0, 1]`. -/
theorem gram_zero_candidate (hG : ResidualGramStatement) (d : ℕ) (S : Finset (Fin d → ℤ)) (h : (Fin d → ℤ) → ℂ)
    (hh : IsHermitianHopping d S h) (f : LatticeL2 d) (u : ℝ → LatticeL2 d) (hu : IsFiniteRangeSolution d S h f u)
    (t : ℝ) (N : ℕ) (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) : ‖u (s * t)‖ ≤ ‖f‖ := by
  have h1 := hG d S h hh f u hu t N ∅ (fun _ _ => 0) (fun _ _ _ => rfl) s hs0 hs1
  rwa [finiteL2_empty, finiteL2_empty, sub_zero, sub_zero, resEnergy, resSupport_empty_cand, polyPairing_empty,
    Complex.zero_re, mul_zero, Real.sqrt_zero, add_zero] at h1

/-- The bound of `gram_zero_candidate` is attained (the PROVED FRG-N): `‖u(s t)‖ = ‖f‖`. -/
theorem gram_zero_candidate_attained (d : ℕ) (S : Finset (Fin d → ℤ)) (h : (Fin d → ℤ) → ℂ)
    (hh : IsHermitianHopping d S h) (f : LatticeL2 d) (u : ℝ → LatticeL2 d) (hu : IsFiniteRangeSolution d S h f u)
    (t s : ℝ) : ‖u (s * t)‖ = ‖f‖ :=
  OscInt.API.finiteRangeNorm d S h hh f u hu (s * t)

/-- **RES-G at `t = 0`** on the complex stencil `{e, −e, 0}`, the quadratic candidate `candQ` (`N = 2`), every datum
`f ∈ ℓ²(ℤ)` (also `f ≠ v_0`, `f` not finitely supported) and `s ∈ [0, 1]`:
`‖f − V(s)‖ ≤ ‖f − v_0‖ + √(s · 226/27)`, where `r_j = (j + 1) v_{j+1}`. -/
theorem gram_time_zero (hG : ResidualGramStatement) (f : LatticeL2 1) (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    ‖f - finiteL2 1 twoT (fun x => ∑ j ∈ Finset.range (2 + 1), (s : ℂ) ^ j * candQ j x)‖ ≤
      ‖f - finiteL2 1 twoT (candQ 0)‖ + Real.sqrt (s * (226 / 27)) := by
  obtain ⟨u, hu⟩ := (OscInt.API.finiteRangeExistsUnique 1 hermS1 hermH1 f).exists
  have h := hG 1 hermS1 hermH1 isHermitian_herm1 f u hu 0 2 twoT candQ candQ_supp s hs0 hs1
  rwa [mul_zero, hu.1, resEnergy_time_zero_herm1] at h

/-- **RES-B with `S = ∅`** (every solution is constant), `t = −5`, the quadratic candidate `candR` (`N = 2`), every
datum `f ∈ ℓ²(ℤ)`: `‖f − V(1)‖ ≤ ‖f − v_0‖ + (√(226/9) + √(113/8) + √(113/18))/3`. -/
theorem bernstein_empty (hB : ResidualBernsteinStatement) (f : LatticeL2 1) :
    ‖f - finiteL2 1 twoT (fun x => ∑ j ∈ Finset.range (2 + 1), candR j x)‖ ≤
      ‖f - finiteL2 1 twoT (candR 0)‖ +
        (Real.sqrt (226 / 9) + Real.sqrt (113 / 8) + Real.sqrt (113 / 18)) / ((2 : ℕ) + 1) := by
  have h := hB 1 ∅ hermH1 (isHermitian_empty 1 hermH1) f (fun _ => f) (const_solution_empty 1 hermH1 f) (-5) 2 twoT
    candR candR_supp
  rwa [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, resBernstein_values.2.2.2.1,
    resBernstein_values.2.2.2.2.1, resBernstein_values.2.2.2.2.2] at h

/-- The Bernstein bound of `bernstein_empty` equals `(3/4) √(226/9)`, and for `f = v_0` it is attained at the site
`2` up to the second site's share: the error there is `(3/4) · 5`. -/
theorem bernstein_empty_value :
    (Real.sqrt (226 / 9) + Real.sqrt (113 / 8) + Real.sqrt (113 / 18)) / ((2 : ℕ) + 1) =
      3 / 4 * Real.sqrt (226 / 9) := by
  have h1 : Real.sqrt (113 / 8) = 3 / 4 * Real.sqrt (226 / 9) := by
    rw [show (113 / 8 : ℝ) = (3 / 4) ^ 2 * (226 / 9) by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  have h2 : Real.sqrt (113 / 18) = 1 / 2 * Real.sqrt (226 / 9) := by
    rw [show (113 / 18 : ℝ) = (1 / 2) ^ 2 * (226 / 9) by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  rw [h1, h2]
  push_cast
  ring

/-! ### `d = 1`, `S = {e, −e}`, `h = 1` (batch PRP's `pmS`, `pmH`): the Taylor candidate of order `1` -/

/-- `H g(n) = g(n − 1) + g(n + 1)` at the site `n`. -/
theorem hopApply_pm_at (g : (Fin 1 → ℤ) → ℂ) (n : ℤ) : hopApply 1 pmS pmH g ![n] = g ![n - 1] + g ![n + 1] := by
  have e1 : (![n] : Fin 1 → ℤ) - latticeUnit 1 0 = ![n - 1] := fin1_ext (by simp [latticeUnit_self])
  have e2 : (![n] : Fin 1 → ℤ) - -latticeUnit 1 0 = ![n + 1] := fin1_ext (by simp [latticeUnit_self])
  rw [hopApply, pmS, Finset.sum_pair e1_ne_neg, e1, e2]
  simp [pmH]

/-- The sites `{−1, 0, 1}`: the support of `δ_0 + i t H δ_0`. -/
def pmT : Finset (Fin 1 → ℤ) := {![-1], ![0], ![1]}

/-- The exact Taylor candidate of order `1` for the datum `δ_0`: `v_0 = δ_0`, `v_1 = i t H δ_0 = i t (δ_e + δ_{−e})`,
`0` beyond. -/
noncomputable def pmCand (t : ℝ) (j : ℕ) (x : Fin 1 → ℤ) : ℂ :=
  if j = 0 then pm0 (x 0) else if j = 1 then Complex.I * t * pm1 (x 0) else 0

theorem pmCand_supp (t : ℝ) : ∀ (j : ℕ) (x : Fin 1 → ℤ), x ∉ pmT → pmCand t j x = 0 := by
  intro j x hx
  simp only [pmT, Finset.mem_insert, Finset.mem_singleton, not_or] at hx
  have h1 : x 0 ≠ -1 := fun e => hx.1 (fin1_ext e)
  have h2 : x 0 ≠ 0 := fun e => hx.2.1 (fin1_ext e)
  have h3 : x 0 ≠ 1 := fun e => hx.2.2 (fin1_ext e)
  have h4 : x 0 - 1 ≠ 0 := fun e => h3 (by omega)
  have h5 : x 0 + 1 ≠ 0 := fun e => h1 (by omega)
  simp [pmCand, pm1, pm0, h2, h4, h5]

/-- `pmCand` is the general Taylor candidate `taylorCand` of order `1` for the datum `δ_0`. -/
theorem pmCand_eq_taylorCand (t : ℝ) : pmCand t = taylorCand 1 pmS pmH (siteDelta 1 0) t 1 := by
  funext j x
  have hx : x = ![x 0] := fin1_ext rfl
  rcases j with _ | _ | j
  · simp [pmCand, taylorCand, siteDelta_one_zero]
  · rw [pmCand, taylorCand, hx]
    simp [hopApply_pm_at, siteDelta_one_zero, pm1]
  · simp [pmCand, taylorCand]

theorem pmCand_zero (t : ℝ) : pmCand t 0 = siteDelta 1 0 :=
  funext fun x => by rw [pmCand, ite_eq_left rfl, siteDelta_one_zero]

theorem sum_pmT {M : Type} [AddCommMonoid M] (F : (Fin 1 → ℤ) → M) :
    ∑ x ∈ pmT, F x = F ![-1] + (F ![0] + F ![1]) := by
  rw [pmT, Finset.sum_insert (by decide), Finset.sum_pair (by decide)]

/-- `T ∪ (T + S) = {−2, …, 2}` for `T = {−1, 0, 1}`. -/
theorem resSupport_pmT : resSupport 1 pmS pmT = {![-2], ![-1], ![0], ![1], ![2]} := by decide

theorem sum_pm5 {M : Type} [AddCommMonoid M] (F : (Fin 1 → ℤ) → M) :
    ∑ x ∈ ({![-2], ![-1], ![0], ![1], ![2]} : Finset (Fin 1 → ℤ)), F x =
      F ![-2] + (F ![-1] + (F ![0] + (F ![1] + F ![2]))) := by
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_pair (by decide)]

/-- **The residual of the Taylor candidate on closed data**: `r_0 = 0` and `r_1 = t² H² δ_0`, which is `t²` at
`±2`, `2 t²` at `0` (the general `resCoeff_taylor_lt`, `resCoeff_taylor_top` give the same). -/
theorem resCoeff_pmCand (t : ℝ) :
    (∀ n : ℤ, resCoeff 1 pmS pmH t 1 (pmCand t) 0 ![n] = 0) ∧
      resCoeff 1 pmS pmH t 1 (pmCand t) 1 ![2] = t ^ 2 ∧ resCoeff 1 pmS pmH t 1 (pmCand t) 1 ![0] = 2 * t ^ 2 ∧
      resCoeff 1 pmS pmH t 1 (pmCand t) 1 ![1] = 0 := by
  refine ⟨fun n => ?_, ?_, ?_, ?_⟩
  · rw [pmCand_eq_taylorCand, resCoeff_taylor_lt 1 pmS pmH _ t 1 0 one_pos]
  · simp [resCoeff, hopApply_pm_at, pmCand, pm1, pm0]
    ring_nf
    simp
  · simp [resCoeff, hopApply_pm_at, pmCand, pm1, pm0]
    ring_nf
    simp
  · simp [resCoeff, hopApply_pm_at, pmCand, pm1, pm0]

/-- **The residual energy of the Taylor candidate of order `1`**: `E = |r_1|²/3 = 6 t⁴/3 = 2 t⁴`, every real `t`. -/
theorem resEnergy_pmCand (t : ℝ) : resEnergy 1 pmS pmH t 1 pmT (pmCand t) = 2 * t ^ 4 := by
  rw [resEnergy, resSupport_pmT]
  norm_num [polyPairing, resCoeff, sum_pm5, hopApply_pm_at, Finset.sum_range_succ, pmCand, pm1, pm0,
    Complex.div_ofNat_re]
  ring

/-- **The Bernstein coefficients of the same residual**: `b_0 = r_0 = 0`, `b_1 = r_0 + r_1`, with
`Σ_x |b_1(x)|² = 6 t⁴`. -/
theorem resBernstein_pmCand (t : ℝ) :
    ∑ x ∈ resSupport 1 pmS pmT, ‖resBernstein 1 pmS pmH t 1 (pmCand t) 0 x‖ ^ 2 = 0 ∧
      ∑ x ∈ resSupport 1 pmS pmT, ‖resBernstein 1 pmS pmH t 1 (pmCand t) 1 x‖ ^ 2 = 6 * t ^ 4 := by
  rw [resSupport_pmT]
  constructor
  · norm_num [resBernstein, resCoeff, sum_pm5, hopApply_pm_at, pmCand, pm1, pm0]
  · norm_num [resBernstein, resCoeff, sum_pm5, hopApply_pm_at, Finset.sum_range_succ, pmCand, pm1, pm0,
      Complex.sq_norm, Complex.normSq_apply]
    ring

/-- **RES-G for the Taylor candidate of order `1`** (`S = {e, −e}`, `h = 1`, datum `δ_0`, every real `t`, also
`t < 0` and `t = 0`, and `s ∈ [0, 1]`): `‖u(s t) − (δ_0 + s i t (δ_e + δ_{−e}))‖ ≤ √(s · 2 t⁴)`; at `s = 1` this is
`√2 t²` in `ℓ²` over all sites. -/
theorem gram_taylor_pm (hG : ResidualGramStatement) (u : ℝ → LatticeL2 1)
    (hu : IsFiniteRangeSolution 1 pmS pmH (lp.single 2 0 1) u) (t s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    ‖u (s * t) - finiteL2 1 pmT (fun x => pm0 (x 0) + s * (Complex.I * t * pm1 (x 0)))‖ ≤
      Real.sqrt (s * (2 * t ^ 4)) := by
  have h := hG 1 pmS pmH isHermitian_pm _ u hu t 1 pmT (pmCand t) (pmCand_supp t) s hs0 hs1
  rw [pmCand_zero, finiteL2_siteDelta 1 pmT 0 (by decide), sub_self, norm_zero, zero_add, resEnergy_pmCand] at h
  simpa [Finset.sum_range_succ, pmCand] using h

/-- **RES-B for the same candidate**: `‖u(t) − (δ_0 + i t (δ_e + δ_{−e}))‖ ≤ √(6 t⁴)/2`, the integral form of the
Taylor remainder `|t|² ‖H² δ_0‖/2!`. -/
theorem bernstein_taylor_pm (hB : ResidualBernsteinStatement) (u : ℝ → LatticeL2 1)
    (hu : IsFiniteRangeSolution 1 pmS pmH (lp.single 2 0 1) u) (t : ℝ) :
    ‖u t - finiteL2 1 pmT (fun x => pm0 (x 0) + Complex.I * t * pm1 (x 0))‖ ≤ Real.sqrt (6 * t ^ 4) / 2 := by
  have h := hB 1 pmS pmH isHermitian_pm _ u hu t 1 pmT (pmCand t) (pmCand_supp t)
  rw [pmCand_zero, finiteL2_siteDelta 1 pmT 0 (by decide), sub_self, norm_zero, zero_add,
    Finset.sum_range_succ, Finset.sum_range_one, (resBernstein_pmCand t).1, (resBernstein_pmCand t).2,
    Real.sqrt_zero, zero_add] at h
  have e : ((1 : ℕ) : ℝ) + 1 = 2 := by norm_num
  rw [e] at h
  simpa [Finset.sum_range_succ, pmCand] using h

/-- **RES-B beats RES-G on the Taylor candidate** (prose, item 3: `(N + 1)!` against `N! √(2N + 1)` at `N = 1`):
`√(6 t⁴)/2 < √(2 t⁴)` for `t ≠ 0`. -/
theorem bernstein_lt_gram_taylor (t : ℝ) (ht : t ≠ 0) : Real.sqrt (6 * t ^ 4) / 2 < Real.sqrt (1 * (2 * t ^ 4)) := by
  have h4 : 0 < t ^ 4 := by positivity
  have e : Real.sqrt (6 * t ^ 4) / 2 = Real.sqrt (6 * t ^ 4 / 4) := by
    rw [show (6 * t ^ 4 / 4 : ℝ) = 6 * t ^ 4 / 2 ^ 2 by norm_num, Real.sqrt_div' _ (by positivity),
      Real.sqrt_sq (by norm_num)]
  rw [e]
  exact Real.sqrt_lt_sqrt (by positivity) (by nlinarith)

/-- Two-sided: the true error of the order-`1` Taylor candidate at the site `0` is at least `|Re u(t, 0) − 1|`, and
RES-G's bound `√2 t²` is within the factor `√2` of the leading term `t²` of `1 − J_0(2t)`. Here only the numbers:
`√(2 t⁴) = √2 t²`. -/
theorem sqrt_two_t4 (t : ℝ) : Real.sqrt (1 * (2 * t ^ 4)) = Real.sqrt 2 * t ^ 2 := by
  rw [one_mul, show (2 * t ^ 4 : ℝ) = 2 * (t ^ 2) ^ 2 by ring, Real.sqrt_mul (by norm_num),
    Real.sqrt_sq (by positivity)]

/-- **The amplitude one hop away** (the PROVED FRG-T at `N = 1`): `|u(t, e) − i t| ≤ 2 t²` for `S = {e, −e}`, `h = 1`,
datum `δ_0`. -/
theorem pm_site (u : ℝ → LatticeL2 1) (hu : IsFiniteRangeSolution 1 pmS pmH (lp.single 2 0 1) u) (t : ℝ) :
    ‖u t ![1] - Complex.I * t‖ ≤ 2 * t ^ 2 := by
  have h := OscInt.API.finiteRangeTaylor 1 pmS pmH isHermitian_pm _ u hu t 1 ![1]
  rw [show (lp.single 2 0 1 : LatticeL2 1) = delta0 1 from rfl, taylorSum_one, hopMass_pm, norm_delta0,
    ite_eq_right (show (![1] : Fin 1 → ℤ) ≠ 0 by decide), ite_eq_left (show (![1] : Fin 1 → ℤ) ∈ pmS by decide)] at h
  have e : (|t| * 2) ^ (1 + 1) / ((1 + 1).factorial : ℝ) * 1 = 2 * t ^ 2 := by
    rw [show (1 + 1 : ℕ) = 2 from rfl, mul_pow, sq_abs]
    norm_num [Nat.factorial]
    ring
  rw [e] at h
  simpa [pmH] using h

/-- `|u(1/10, e)| ≥ 1/10 − 2/100 = 2/25`: the solution has left `δ_0`. -/
theorem pm_site_lower (u : ℝ → LatticeL2 1) (hu : IsFiniteRangeSolution 1 pmS pmH (lp.single 2 0 1) u) :
    2 / 25 ≤ ‖u (1 / 10) ![1]‖ := by
  have h := pm_site u hu (1 / 10)
  have h2 := norm_sub_norm_le (Complex.I * ((1 / 10 : ℝ) : ℂ)) (Complex.I * ((1 / 10 : ℝ) : ℂ) - u (1 / 10) ![1])
  rw [sub_sub_cancel, norm_sub_rev] at h2
  have h3 : ‖Complex.I * ((1 / 10 : ℝ) : ℂ)‖ = 1 / 10 := by
    rw [norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num), one_mul]
  rw [h3] at h2
  norm_num at h h2 ⊢
  linarith

/-- **The error of any candidate that vanishes at the site `e`** is at least `2/25` at `t = 1/10`. -/
theorem pm_err_lower (u : ℝ → LatticeL2 1) (hu : IsFiniteRangeSolution 1 pmS pmH (lp.single 2 0 1) u)
    (T : Finset (Fin 1 → ℤ)) (hT : (![1] : Fin 1 → ℤ) ∉ T) (c : (Fin 1 → ℤ) → ℂ) :
    2 / 25 ≤ ‖u (1 / 10) - finiteL2 1 T c‖ := by
  have h := coord_le 1 (u (1 / 10)) T c ![1]
  rw [ite_eq_right hT, sub_zero] at h
  exact (pm_site_lower u hu).trans h

/-- The mismatch of the unit datum with a one-site candidate that is `1` at the origin is `0`. -/
theorem mismatch_site0 (c : (Fin 1 → ℤ) → ℂ) (hc : c ![0] = 1) :
    ‖(lp.single 2 0 1 : LatticeL2 1) - finiteL2 1 {![0]} c‖ = 0 := by
  rw [finiteL2_singleton, hc, show (![0] : Fin 1 → ℤ) = 0 by decide, sub_self, norm_zero]

/-! ### RES-D on closed data -/

/-- The dual candidate on `T′ = {2, 5}`: `w_0 = (1 + 2i, 3)`, `w_1 = (1/2, i/3)`, `0` beyond. -/
noncomputable def dualW : ℕ → (Fin 1 → ℤ) → ℂ := fun j =>
  twoSite' (seq3 (1 + 2 * Complex.I) (1 / 2) 0 j) (seq3 3 (Complex.I / 3) 0 j)

theorem dualW_supp : ∀ (j : ℕ) (x : Fin 1 → ℤ), x ∉ twoT' → dualW j x = 0 := twoSite'_supp _ _

/-- The datum `(2, −1 + 2i)` on the sites `(2, −3)`: it differs from `v_0 = (2 − i, −1 + 2i)` by `i` at the site `2`. -/
noncomputable def dataG : LatticeL2 1 := finiteL2 1 twoT (twoSite 2 (-1 + 2 * Complex.I))

theorem dataG_apply : (dataG : (Fin 1 → ℤ) → ℂ) ![2] = 2 ∧ (dataG : (Fin 1 → ℤ) → ℂ) ![5] = 0 := by
  constructor
  · rw [dataG, finiteL2_apply, ite_eq_left (by decide), twoSite_A]
  · rw [dataG, finiteL2_apply, ite_eq_right (by decide)]

/-- `‖dataG − v_0‖ = 1` for `v_0 = candL 0`. -/
theorem norm_dataG_sub : ‖dataG - finiteL2 1 twoT (candL 0)‖ = 1 := by
  have h : ‖dataG - finiteL2 1 twoT (candL 0)‖ ^ 2 = 1 := by
    rw [dataG, finiteL2_sub, norm_finiteL2_sq, sum_twoT_real]
    simp [candL, twoSite_A, twoSite_B, seq3]
  nlinarith [norm_nonneg (dataG - finiteL2 1 twoT (candL 0))]

/-- **Dual energies with `S = ∅`**: read with `M = 0` the dual candidate is constant, `D = 0` (an exact adjoint
solution); read with `M = 1`, `D = |w_1|² = 1/4 + 1/9 = 13/36`. -/
theorem dual_energy_empty :
    resEnergy 1 ∅ hermH1 7 0 twoT' dualW = 0 ∧ resEnergy 1 ∅ hermH1 7 1 twoT' dualW = 13 / 36 := by
  constructor
  · simp [resEnergy, polyPairing, resCoeff, resSupport, hopApply]
  · simp [resEnergy, polyPairing, resCoeff, resSupport, hopApply, sum_twoT', Finset.sum_range_succ, dualW,
      twoSite'_A, twoSite'_C, seq3, map_ofNat, Complex.div_ofNat_re, Complex.div_ofNat_im]
    norm_num

/-- **The corrected centre is exact for a constant dual candidate** (`S = ∅`, `M = 0`, `N = 2`, `candR`, every datum
`f`; unconditional): `⟨g, f⟩ = ⟨g, V(1)⟩ + ⟨w_0, f − v_0⟩ − Σ_k ⟨w_0, r_k⟩/(k + 1)`. -/
theorem dual_centre_empty (f : LatticeL2 1) :
    (∑ x ∈ twoT', (starRingEnd ℂ) (∑ j ∈ Finset.range (0 + 1), dualW j x) * f x) -
      ((∑ x ∈ twoT', (starRingEnd ℂ) (∑ j ∈ Finset.range (0 + 1), dualW j x) *
          (∑ k ∈ Finset.range (2 + 1), candR k x)) +
        (∑ x ∈ twoT', (starRingEnd ℂ) (dualW 0 x) * (f x - candR 0 x)) -
        polyPairing 1 (twoT' ∪ resSupport 1 ∅ twoT) 0 2 dualW (resCoeff 1 ∅ hermH1 7 2 candR)) = 0 := by
  rw [resSupport_empty]
  simp [polyPairing, resCoeff, hopApply, sum_twoT', sum_twoT'_union, Finset.sum_range_succ, dualW, candR, twoSite_A,
    twoSite_B, twoSite_C, twoSite'_A, twoSite'_B, twoSite'_C, seq3]
  ring

/-- **RES-D with a constant dual candidate** (`W ≡ g`, `M = 0`, `S = ∅`, `N = 2`, every datum `f ∈ ℓ²(ℤ)`): the
radius is `0`, so the corrected centre, written with `polyPairing` as in the statement, is the functional
`conj(1 + 2i) f(2) + 3 f(5)` itself. -/
theorem dual_exact_empty (hD : ResidualDualStatement) (f : LatticeL2 1) :
    (∑ x ∈ twoT', (starRingEnd ℂ) (∑ j ∈ Finset.range (0 + 1), dualW j x) *
        (∑ k ∈ Finset.range (2 + 1), candR k x)) +
      (∑ x ∈ twoT', (starRingEnd ℂ) (dualW 0 x) * (f x - candR 0 x)) -
      polyPairing 1 (twoT' ∪ resSupport 1 ∅ twoT) 0 2 dualW (resCoeff 1 ∅ hermH1 7 2 candR) =
        (1 - 2 * Complex.I) * f ![2] + 3 * f ![5] := by
  have h := hD 1 ∅ hermH1 (isHermitian_empty 1 hermH1) f (fun _ => f) (const_solution_empty 1 hermH1 f) 7 2 twoT
    candR candR_supp 0 twoT' dualW dualW_supp
  rw [dual_energy_empty.1, Real.sqrt_zero, zero_mul] at h
  have h0 := sub_eq_zero.1 (norm_le_zero_iff.1 h)
  rw [← h0]
  simp [sum_twoT', dualW, twoSite'_A, twoSite'_C, seq3, map_ofNat, sub_eq_add_neg]

/-- **RES-D with a mismatch** (`S = ∅`, `M = 1`, `N = 0`, datum `dataG ≠ v_0`): the defect of the corrected centre is
`⟨w_1, f − v_0⟩ = i/2`, and the statement bounds it by `√D ‖f − v_0‖ = √(13/36)`: `1/2 ≤ √(13/36)`. -/
theorem dual_empty_mismatch (hD : ResidualDualStatement) : (1 / 2 : ℝ) ≤ Real.sqrt (13 / 36) := by
  have h := hD 1 ∅ hermH1 (isHermitian_empty 1 hermH1) dataG (fun _ => dataG) (const_solution_empty 1 hermH1 dataG)
    7 0 twoT candL candL_supp 1 twoT' dualW dualW_supp
  rw [dual_energy_empty.2, norm_dataG_sub, resEnergy_empty_values.2.2.2, zero_div, Real.sqrt_zero, add_zero,
    mul_one, resSupport_empty] at h
  have e : (∑ x ∈ twoT', (starRingEnd ℂ) (∑ j ∈ Finset.range (1 + 1), dualW j x) * (dataG : (Fin 1 → ℤ) → ℂ) x) -
      ((∑ x ∈ twoT', (starRingEnd ℂ) (∑ j ∈ Finset.range (1 + 1), dualW j x) *
          (∑ k ∈ Finset.range (0 + 1), candL k x)) +
        (∑ x ∈ twoT', (starRingEnd ℂ) (dualW 0 x) * ((dataG : (Fin 1 → ℤ) → ℂ) x - candL 0 x)) -
        polyPairing 1 (twoT' ∪ twoT) 1 0 dualW (resCoeff 1 ∅ hermH1 7 0 candL)) = Complex.I / 2 := by
    simp [polyPairing, resCoeff, hopApply, sum_twoT', Finset.sum_range_succ, dualW, candL, twoSite_A,
      twoSite_C, twoSite'_A, twoSite'_C, seq3, dataG_apply.1, dataG_apply.2, map_ofNat]
    ring
  rw [e] at h
  simpa using h

/-- The energies of the one-site dual data: `D = 1/3` for the dual candidate `1 + s i` (`h(0) = 1`, `t = 1`, `M = 1`),
`E = 0` for the zero candidate. -/
theorem dual_dim0_energy : resEnergy 0 {0} oneH0 1 1 {0} (dimCand (seq3 1 Complex.I 0)) = 1 / 3 ∧
    resEnergy 0 {0} oneH0 1 0 ∅ (fun _ _ => 0) = 0 := by
  constructor
  · rw [resEnergy, resSupport_dim0]
    norm_num [polyPairing, resCoeff, hopApply, Finset.sum_range_succ, dimCand, seq3, oneH0, Complex.div_ofNat_re]
  · rw [resEnergy, resSupport_empty_cand, polyPairing_empty, Complex.zero_re]

/-- **RES-D on one site with dynamics** (`d = 0`, `h(0) = 1`, `t = 1`, datum `i δ_0`, the zero candidate `T = ∅`,
the dual candidate `1 + s i` of order `M = 1`, which solves the adjoint equation to first order):
`|conj(1 + i) e^{i} i − i| ≤ √(1/3)`; the left side is `≈ 0.486`, the right `≈ 0.577`. -/
theorem dual_dim0 (hD : ResidualDualStatement) :
    ‖(1 - Complex.I) * (Complex.exp Complex.I * Complex.I) - Complex.I‖ ≤ Real.sqrt (1 / 3) := by
  have h := hD 0 {0} oneH0 isHermitian_oneH0 (lp.single 2 0 Complex.I) _
    (expSol_solution oneH0 (lp.single 2 0 Complex.I)) 1 0 ∅ (fun _ _ => 0) (fun _ _ _ => rfl) 1 {0}
    (dimCand (seq3 1 Complex.I 0)) (dim0_supp _)
  rw [dual_dim0_energy.1, dual_dim0_energy.2, finiteL2_empty, sub_zero, lp.norm_single (by norm_num), Complex.norm_I,
    zero_div, Real.sqrt_zero,
    add_zero, mul_one, resSupport_empty_cand, Finset.union_empty] at h
  simp only [Finset.sum_singleton] at h
  rw [expSol_single] at h
  simpa [polyPairing, resCoeff, hopApply, Finset.sum_range_succ, dimCand, seq3, oneH0, sub_eq_add_neg] using h

/-- **RES-D with a constant dual candidate on a lattice with dynamics** (`S = {e, −e}`, `h = 1`, datum and candidate
`δ_0` with `N = 0`, the functional `g = δ_e` with `M = 0`, every real `t`): the corrected centre is `i t` and
`|u(t, e) − i t| ≤ √(2 t²) √(2 t²/2) = √2 t²`, sharper than FRG-T's `2 t²` at this site. -/
theorem dual_pm (hD : ResidualDualStatement) (u : ℝ → LatticeL2 1)
    (hu : IsFiniteRangeSolution 1 pmS pmH (lp.single 2 0 1) u) (t : ℝ) :
    ‖u t ![1] - Complex.I * t‖ ≤ Real.sqrt (2 * t ^ 2) * Real.sqrt (2 * t ^ 2 / 2) := by
  have hv : ∀ (j : ℕ) (x : Fin 1 → ℤ), x ∉ ({![0]} : Finset (Fin 1 → ℤ)) →
      (fun (_ : ℕ) (x : Fin 1 → ℤ) => pm0 (x 0)) j x = 0 := by
    intro j x hx
    have h2 : x 0 ≠ 0 := fun e => hx (Finset.mem_singleton.2 (fin1_ext e))
    simp [pm0, h2]
  have hw : ∀ (j : ℕ) (x : Fin 1 → ℤ), x ∉ ({![1]} : Finset (Fin 1 → ℤ)) →
      (fun (_ : ℕ) (x : Fin 1 → ℤ) => pm0 (x 0 - 1)) j x = 0 := by
    intro j x hx
    have h2 : x 0 - 1 ≠ 0 := fun e => hx (Finset.mem_singleton.2 (fin1_ext (by simpa using sub_eq_zero.1 e)))
    simp [pm0, h2]
  have h := hD 1 pmS pmH isHermitian_pm _ u hu t 0 {![0]} (fun _ x => pm0 (x 0)) hv 0 {![1]}
    (fun _ x => pm0 (x 0 - 1)) hw
  have hE : resEnergy 1 pmS pmH t 0 {![0]} (fun _ x => pm0 (x 0)) = 2 * t ^ 2 := by
    rw [resEnergy, show resSupport 1 pmS {![0]} = pmT by decide]
    norm_num [polyPairing, resCoeff, sum_pmT, hopApply_pm_at, pm0]
    ring
  have hD' : resEnergy 1 pmS pmH t 0 {![1]} (fun _ x => pm0 (x 0 - 1)) = 2 * t ^ 2 := by
    rw [resEnergy, show resSupport 1 pmS {![1]} = {![0], ![1], ![2]} by decide, polyPairing]
    simp only [Finset.sum_insert (show (![0] : Fin 1 → ℤ) ∉ ({![1], ![2]} : Finset (Fin 1 → ℤ)) by decide),
      Finset.sum_pair (show (![1] : Fin 1 → ℤ) ≠ ![2] by decide)]
    norm_num [resCoeff, hopApply_pm_at, pm0]
    ring
  rw [hE, hD', mismatch_site0 _ (by simp [pm0]), zero_add,
    show ({![1]} : Finset (Fin 1 → ℤ)) ∪ resSupport 1 pmS {![0]} = pmT by decide] at h
  simp only [Finset.sum_singleton, single_apply_ne 1 (show (![1] : Fin 1 → ℤ) ≠ 0 by decide)] at h
  simpa [polyPairing, sum_pmT, resCoeff, hopApply_pm_at, pm0] using h

/-- `√(2 t²) √(2 t²/2) = √2 t²`. -/
theorem dual_pm_value (t : ℝ) : Real.sqrt (2 * t ^ 2) * Real.sqrt (2 * t ^ 2 / 2) = Real.sqrt 2 * t ^ 2 := by
  rw [show (2 * t ^ 2 / 2 : ℝ) = t ^ 2 by ring, Real.sqrt_mul (by norm_num), Real.sqrt_sq_eq_abs, mul_assoc,
    abs_mul_abs_self, ← sq]

/-- **RES-D with the trivial dual candidate** (`W = 0`, `T′ = ∅`, any `M`): the statement says that the pairing of
`0` with the residual vanishes, every `d`, Hermitian `S`, `h`, datum, candidate. -/
theorem dual_zero (hD : ResidualDualStatement) (d : ℕ) (S : Finset (Fin d → ℤ)) (h : (Fin d → ℤ) → ℂ)
    (hh : IsHermitianHopping d S h) (f : LatticeL2 d) (u : ℝ → LatticeL2 d) (hu : IsFiniteRangeSolution d S h f u)
    (t : ℝ) (N : ℕ) (T : Finset (Fin d → ℤ)) (v : ℕ → (Fin d → ℤ) → ℂ) (hv : ∀ j x, x ∉ T → v j x = 0) (M : ℕ) :
    polyPairing d (∅ ∪ resSupport d S T) M N (fun _ _ => 0) (resCoeff d S h t N v) = 0 := by
  have h1 := hD d S h hh f u hu t N T v hv M ∅ (fun _ _ => 0) (fun _ _ _ => rfl)
  rw [resEnergy, resSupport_empty_cand, polyPairing_empty, Complex.zero_re, Real.sqrt_zero, zero_mul] at h1
  simpa using h1

/-- The same pairing computed from the definition: `0`. -/
theorem polyPairing_zero_left (d : ℕ) (P : Finset (Fin d → ℤ)) (M N : ℕ) (b : ℕ → (Fin d → ℤ) → ℂ) :
    polyPairing d P M N (fun _ _ => 0) b = 0 := by
  simp [polyPairing]

/-! ### Bites: each hypothesis and each part of the bounds matters -/

/-- The error at the site `2` of a candidate on `T = {2, −3}` for the datum `dataF`: `|z| ≤ ‖dataF − V‖` when
`V(2) = (2 − i) + z`. -/
theorem two_err (c : (Fin 1 → ℤ) → ℂ) (z : ℂ) (hz : c ![2] = 2 - Complex.I + z) :
    ‖z‖ ≤ ‖dataF - finiteL2 1 twoT c‖ := by
  have h := two_coord (2 - Complex.I) (-1 + 2 * Complex.I) c
  rwa [hz, sub_add_cancel_left, norm_neg] at h

/-- The mismatch of `dataF` with a candidate whose `v_0` is `(2 − i, −1 + 2i)` is `0`. -/
theorem dataF_mismatch (v₀ : (Fin 1 → ℤ) → ℂ) (h : v₀ = twoSite (2 - Complex.I) (-1 + 2 * Complex.I)) :
    ‖dataF - finiteL2 1 twoT v₀‖ = 0 := by
  rw [h, dataF, sub_self, norm_zero]

theorem cand_zero : candL 0 = twoSite (2 - Complex.I) (-1 + 2 * Complex.I) ∧
    candQ 0 = twoSite (2 - Complex.I) (-1 + 2 * Complex.I) ∧
    candR 0 = twoSite (2 - Complex.I) (-1 + 2 * Complex.I) := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [candL, candQ, candR, seq3]

/-- `|r (3 + 4i)| = 5 |r|` for real `r`. -/
theorem norm_real_mul_three_four (r : ℝ) : ‖(r : ℂ) * (3 + 4 * Complex.I)‖ = |r| * 5 := by
  rw [norm_mul, norm_three_four, Complex.norm_real, Real.norm_eq_abs]

/-- **RES-G is attained up to the second site, and `E` cannot be made smaller** (`S = ∅`, `N = 1`, `f = v_0`,
`s = 1`): the error at the site `2` is `|3 + 4i| = 5` while `E = 226/9 ≈ 25.1`; with any `E′ < 25` in place of `E`
the inequality fails (so do `1/(j + k + 2)`, a bilinear pairing, the imaginary part, an interior restriction). -/
theorem bite_gram_sharp (E' : ℝ) (hE : E' < 25) :
    ¬ ‖dataF - finiteL2 1 twoT (fun x => ∑ j ∈ Finset.range (1 + 1), ((1 : ℝ) : ℂ) ^ j * candL j x)‖ ≤
      ‖dataF - finiteL2 1 twoT (candL 0)‖ + Real.sqrt (1 * E') := by
  intro h
  have h1 := (two_err _ (3 + 4 * Complex.I) (by simp [Finset.sum_range_succ, candL, twoSite_A, seq3])).trans h
  rw [dataF_mismatch _ cand_zero.1, zero_add, norm_three_four] at h1
  exact absurd h1 (not_le.2 (sqrt_lt_of_lt_sq (by norm_num) (by linarith)))

/-- **The root is on `s E`, not `s √E`** (`S = ∅`, `N = 2`, `candQ`, whose residual `(1 − σ) c` is largest at the
start of the cell, `s = 1/2`): the error at the site `2` is `(3/8) · 5 = 15/8`, more than `(1/2) √(226/27) ≈ 1.447`;
RES-G's `√((1/2) · 226/27) ≈ 2.046` holds. -/
theorem bite_gram_root :
    ¬ ‖dataF - finiteL2 1 twoT (fun x => ∑ j ∈ Finset.range (2 + 1), ((1 / 2 : ℝ) : ℂ) ^ j * candQ j x)‖ ≤
      ‖dataF - finiteL2 1 twoT (candQ 0)‖ + 1 / 2 * Real.sqrt (resEnergy 1 ∅ hermH1 7 2 twoT candQ) := by
  intro h
  have h1 := (two_err _ (((3 / 8 : ℝ) : ℂ) * (3 + 4 * Complex.I)) (by
    simp [Finset.sum_range_succ, candQ, twoSite_A, seq3]
    ring)).trans h
  rw [dataF_mismatch _ cand_zero.2.1, zero_add, norm_real_mul_three_four, resEnergy_empty_values.2.1] at h1
  have h2 : Real.sqrt (226 / 27) < 3 := sqrt_lt_of_lt_sq (by norm_num) (by norm_num)
  rw [abs_of_pos (by norm_num)] at h1
  linarith

/-- **`s` must lie in `[0, 1]`** (`S = ∅`, `N = 1`, `candL`, `f = v_0`): at `s = −1` the bound `√(s E)` is `0` and
the error is at least `5`; at `s = 4` the error is at least `20 > √(4 · 226/9) ≈ 10.02`. -/
theorem bite_gram_s_range :
    (¬ ‖dataF - finiteL2 1 twoT (fun x => ∑ j ∈ Finset.range (1 + 1), ((-1 : ℝ) : ℂ) ^ j * candL j x)‖ ≤
      ‖dataF - finiteL2 1 twoT (candL 0)‖ + Real.sqrt (-1 * resEnergy 1 ∅ hermH1 7 1 twoT candL)) ∧
    ¬ ‖dataF - finiteL2 1 twoT (fun x => ∑ j ∈ Finset.range (1 + 1), ((4 : ℝ) : ℂ) ^ j * candL j x)‖ ≤
      ‖dataF - finiteL2 1 twoT (candL 0)‖ + Real.sqrt (4 * resEnergy 1 ∅ hermH1 7 1 twoT candL) := by
  constructor
  · intro h
    have h1 := (two_err _ (((-1 : ℝ) : ℂ) * (3 + 4 * Complex.I)) (by
      simp [Finset.sum_range_succ, candL, twoSite_A, seq3])).trans h
    rw [dataF_mismatch _ cand_zero.1, zero_add, norm_real_mul_three_four, resEnergy_empty_values.1] at h1
    exact absurd h1 (not_le.2 (sqrt_lt_of_lt_sq (by norm_num) (by norm_num)))
  · intro h
    have h1 := (two_err _ (((4 : ℝ) : ℂ) * (3 + 4 * Complex.I)) (by
      simp [Finset.sum_range_succ, candL, twoSite_A, seq3])).trans h
    rw [dataF_mismatch _ cand_zero.1, zero_add, norm_real_mul_three_four, resEnergy_empty_values.1] at h1
    exact absurd h1 (not_le.2 (sqrt_lt_of_lt_sq (by norm_num) (by norm_num)))

/-- **The candidate is `Σ s^j v_j`, not `Σ v_j`** (`S = ∅`, `candL`, `f = v_0`, `s = 0`): `‖f − (v_0 + v_1)‖ ≥ 5`
against the bound `√(0 · E) = 0`. -/
theorem bite_gram_scaling :
    ¬ ‖dataF - finiteL2 1 twoT (fun x => ∑ j ∈ Finset.range (1 + 1), candL j x)‖ ≤
      ‖dataF - finiteL2 1 twoT (candL 0)‖ + Real.sqrt (0 * resEnergy 1 ∅ hermH1 7 1 twoT candL) := by
  intro h
  have h1 := (two_err _ (3 + 4 * Complex.I) (by simp [Finset.sum_range_succ, candL, twoSite_A, seq3])).trans h
  rw [dataF_mismatch _ cand_zero.1, zero_add, norm_three_four, zero_mul, Real.sqrt_zero] at h1
  norm_num at h1

/-- **The mismatch term `‖f − v_0‖` cannot be dropped** (`S = ∅`, the zero candidate `T = ∅`, `N = 0`,
`f = dataF ≠ 0`): the error is `‖f‖ = √10` and `E = 0`. -/
theorem bite_gram_mismatch :
    ¬ ‖dataF - finiteL2 1 ∅ (fun _ => ∑ j ∈ Finset.range (0 + 1), ((1 : ℝ) : ℂ) ^ j * (0 : ℂ))‖ ≤
      Real.sqrt (1 * resEnergy 1 ∅ hermH1 7 0 ∅ (fun _ _ => 0)) := by
  intro h
  rw [finiteL2_empty, sub_zero, resEnergy, resSupport_empty_cand, polyPairing_empty, Complex.zero_re, mul_zero,
    Real.sqrt_zero] at h
  have h2 := norm_dataF_sq
  nlinarith [norm_nonneg dataF]

/-- The candidate `v_0 = 5 f`, `v_1 = f` for `f = dataF` (`N = 1`): at `s = 0` its error is `‖f − v_0‖ = 4 ‖f‖`. -/
noncomputable def candP : ℕ → (Fin 1 → ℤ) → ℂ := fun j =>
  twoSite (seq3 (5 * (2 - Complex.I)) (2 - Complex.I) 0 j) (seq3 (5 * (-1 + 2 * Complex.I)) (-1 + 2 * Complex.I) 0 j)

theorem candP_supp : ∀ (j : ℕ) (x : Fin 1 → ℤ), x ∉ twoT → candP j x = 0 := twoSite_supp _ _

/-- **The mismatch is with `v_0`, not `v_1`** (`S = ∅`, `candP`, `s = 0`): the error at the site `2` is
`4 |2 − i| ≥ 8`, while `‖f − v_1‖ = 0` and `√(0 · E) = 0`. -/
theorem bite_gram_initial :
    ¬ ‖dataF - finiteL2 1 twoT (fun x => ∑ j ∈ Finset.range (1 + 1), ((0 : ℝ) : ℂ) ^ j * candP j x)‖ ≤
      ‖dataF - finiteL2 1 twoT (candP 1)‖ + Real.sqrt (0 * resEnergy 1 ∅ hermH1 7 1 twoT candP) := by
  intro h
  have h1 := (two_err _ (((4 : ℝ) : ℂ) * (2 - Complex.I)) (by
    simp [Finset.sum_range_succ, candP, twoSite_A, seq3]
    ring)).trans h
  rw [dataF_mismatch _ (by simp [candP, seq3]), zero_add, zero_mul, Real.sqrt_zero] at h1
  have h2 := Complex.abs_re_le_norm (((4 : ℝ) : ℂ) * (2 - Complex.I))
  have h3 : (((4 : ℝ) : ℂ) * (2 - Complex.I)).re = 8 := by simp; norm_num
  rw [h3, abs_of_pos (by norm_num)] at h2
  linarith

/-- **The exterior counts** (prose, item 2; `S = {e, −e}`, `h = 1`, `f = v_0 = δ_0`, `N = 0`, `t = 1/10`, `s = 1`):
with the residual summed over `T = {0}` only, the energy is `0` and the bound would be `‖u(t) − δ_0‖ ≤ 0`, but
`|u(1/10, e)| ≥ 2/25` (the PROVED FRG-T); with `T ∪ (T + S)` the energy is `2 t²`. -/
theorem bite_gram_exterior (u : ℝ → LatticeL2 1) (hu : IsFiniteRangeSolution 1 pmS pmH (lp.single 2 0 1) u) :
    resEnergy 1 pmS pmH (1 / 10) 0 {0} (fun _ => siteDelta 1 0) = 2 * (1 / 10) ^ 2 ∧
    ¬ ‖u (1 * (1 / 10)) - finiteL2 1 {0} (fun x => ∑ j ∈ Finset.range (0 + 1), ((1 : ℝ) : ℂ) ^ j * siteDelta 1 0 x)‖ ≤
      ‖(lp.single 2 0 1 : LatticeL2 1) - finiteL2 1 {0} (siteDelta 1 0)‖ +
        Real.sqrt (1 * (polyPairing 1 {0} 0 0 (resCoeff 1 pmS pmH (1 / 10) 0 (fun _ => siteDelta 1 0))
          (resCoeff 1 pmS pmH (1 / 10) 0 (fun _ => siteDelta 1 0))).re) := by
  constructor
  · rw [resEnergy_delta0, sum_norm_sq_values.2.2]
    ring
  · intro h
    rw [interior_energy_delta0 1 pmS pmH (1 / 10) (by decide), mul_zero, Real.sqrt_zero, add_zero,
      finiteL2_siteDelta 1 {0} 0 (Finset.mem_singleton_self 0), sub_self, norm_zero, one_mul] at h
    have h1 := pm_err_lower u hu {0} (by decide)
      (fun x => ∑ j ∈ Finset.range (0 + 1), ((1 : ℝ) : ℂ) ^ j * siteDelta 1 0 x)
    linarith

/-- **The support hypothesis is needed** (`S = {e, −e}`, `h = 1`, `T = {0}`, `N = 0`, `t = 1/10`): the function
`δ_0 − δ_2 − δ_{−2}` does not vanish outside `T`; its `H`-image vanishes on `T ∪ (T + S) = {−1, 0, 1}`, so the energy
computed there is `0`, the mismatch with `finiteL2 T` is `0`, and the bound would be `‖u(t) − δ_0‖ ≤ 0`. -/
theorem bite_gram_support (u : ℝ → LatticeL2 1) (hu : IsFiniteRangeSolution 1 pmS pmH (lp.single 2 0 1) u) :
    resEnergy 1 pmS pmH (1 / 10) 0 {![0]} (fun _ x => pm0 (x 0) - pm0 (x 0 - 2) - pm0 (x 0 + 2)) = 0 ∧
    ¬ ‖u (1 * (1 / 10)) - finiteL2 1 {![0]} (fun x => ∑ j ∈ Finset.range (0 + 1),
          ((1 : ℝ) : ℂ) ^ j * (pm0 (x 0) - pm0 (x 0 - 2) - pm0 (x 0 + 2)))‖ ≤
      ‖(lp.single 2 0 1 : LatticeL2 1) - finiteL2 1 {![0]} (fun x => pm0 (x 0) - pm0 (x 0 - 2) - pm0 (x 0 + 2))‖ +
        Real.sqrt (1 * resEnergy 1 pmS pmH (1 / 10) 0 {![0]}
          (fun _ x => pm0 (x 0) - pm0 (x 0 - 2) - pm0 (x 0 + 2))) := by
  have hE : resEnergy 1 pmS pmH (1 / 10) 0 {![0]} (fun _ x => pm0 (x 0) - pm0 (x 0 - 2) - pm0 (x 0 + 2)) = 0 := by
    rw [resEnergy, show resSupport 1 pmS {![0]} = pmT by decide]
    norm_num [polyPairing, resCoeff, sum_pmT, hopApply_pm_at, pm0]
  refine ⟨hE, fun h => ?_⟩
  rw [hE, mul_zero, Real.sqrt_zero, add_zero, mismatch_site0 _ (by simp [pm0]), one_mul] at h
  have h1 := pm_err_lower u hu {![0]} (by decide) (fun x => ∑ j ∈ Finset.range (0 + 1),
    ((1 : ℝ) : ℂ) ^ j * (pm0 (x 0) - pm0 (x 0 - 2) - pm0 (x 0 + 2)))
  linarith

/-- `d = 0`, `h(0) = 1`, `t = 1`: the solution with datum `a δ_0` is `e^{i} a`. -/
theorem expSol_one (a : ℂ) : (expSol oneH0 (lp.single 2 0 a) 1 : (Fin 0 → ℤ) → ℂ) 0 = Complex.exp Complex.I * a := by
  rw [expSol_single]
  simp [oneH0]

/-- `Re e^{i} = cos 1`, `Im e^{i} = sin 1`. -/
theorem exp_I_parts : (Complex.exp Complex.I).re = Real.cos 1 ∧ (Complex.exp Complex.I).im = Real.sin 1 := by
  simp [Complex.exp_re, Complex.exp_im]

/-- `d = 0`, `h(0) = −i` (not Hermitian): the solution with datum `δ_0` is `e^{t}`. -/
theorem expSol_negI (t : ℝ) :
    (expSol (fun _ => -Complex.I) (lp.single 2 0 1) t : (Fin 0 → ℤ) → ℂ) 0 = Complex.exp (t : ℂ) := by
  rw [expSol_single, mul_one, show Complex.I * -Complex.I * (t : ℂ) = (t : ℂ) by
    rw [mul_neg, Complex.I_mul_I]; ring]

/-- `|e^{x} − c| = e^{x} − c` for real `c < e^{x}`, in `ℂ`. -/
theorem norm_cexp_sub (x c : ℝ) (h : c < Real.exp x) : ‖Complex.exp (x : ℂ) - (c : ℂ)‖ = Real.exp x - c := by
  rw [← Complex.ofReal_exp, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]

/-- **The error of a one-site candidate with `V = 1` against `e^{i}`** (`d = 0`, `h(0) = 1`, `t = 1`, datum `δ_0`):
`‖u(1) − V‖ > 1/2`. -/
theorem dim0_err_lower (c : (Fin 0 → ℤ) → ℂ) (hc : c 0 = 1) :
    1 / 2 < ‖expSol oneH0 (lp.single 2 0 1) 1 - finiteL2 0 {0} c‖ := by
  have h := dim0_coord (expSol oneH0 (lp.single 2 0 1) 1) c
  rw [expSol_one, mul_one, hc] at h
  exact norm_exp_I_sub_one.trans_le h

/-- **Hermitian is needed in RES-G** (`d = 0`, `h(0) = −i`, `f = v_0 = δ_0`, `N = 0`, `t = 1`, `s = 1`): the hopping
is not Hermitian, `u(t) = e^{t} δ_0`, `r_0 = −t δ_0`, `E = t² = 1`, and `‖u(1) − δ_0‖ = e − 1 > 1 = √E`. The shift of
the prose (item 1) is the same failure on `ℤ`; its solution `(it)^x/x!` is not constructed here. -/
theorem bite_gram_hermitian : ¬ IsHermitianHopping 0 {0} (fun _ => -Complex.I) ∧
    IsFiniteRangeSolution 0 {0} (fun _ => -Complex.I) (lp.single 2 0 1)
      (expSol (fun _ => -Complex.I) (lp.single 2 0 1)) ∧
    ¬ ‖expSol (fun _ => -Complex.I) (lp.single 2 0 1) (1 * 1) -
          finiteL2 0 {0} (fun x => ∑ j ∈ Finset.range (0 + 1), ((1 : ℝ) : ℂ) ^ j * dimCand (seq3 1 0 0) j x)‖ ≤
      ‖(lp.single 2 0 1 : LatticeL2 0) - finiteL2 0 {0} (dimCand (seq3 1 0 0) 0)‖ +
        Real.sqrt (1 * resEnergy 0 {0} (fun _ => -Complex.I) 1 0 {0} (dimCand (seq3 1 0 0))) := by
  refine ⟨not_hermitian_onsite, expSol_solution _ _, fun h => ?_⟩
  have hE : resEnergy 0 {0} (fun _ => -Complex.I) 1 0 {0} (dimCand (seq3 1 0 0)) = 1 := by
    rw [resEnergy, resSupport_dim0]
    norm_num [polyPairing, resCoeff, hopApply, dimCand, seq3]
  have h1 := (dim0_coord _ _).trans h
  rw [hE, dim0_mismatch, mul_one, expSol_negI, Real.sqrt_one] at h1
  have h2 := norm_cexp_sub 1 1 (by linarith [Real.exp_one_gt_d9])
  simp only [Complex.ofReal_one] at h2
  simp [dimCand, seq3] at h1
  rw [h2] at h1
  linarith [Real.exp_one_gt_d9]

/-- **Hermitian is needed in RES-B** (the same data; `b_0 = r_0`, the bound is `|t| = 1 < e − 1`). -/
theorem bite_bernstein_hermitian :
    ¬ ‖expSol (fun _ => -Complex.I) (lp.single 2 0 1) 1 -
          finiteL2 0 {0} (fun x => ∑ j ∈ Finset.range (0 + 1), dimCand (seq3 1 0 0) j x)‖ ≤
      ‖(lp.single 2 0 1 : LatticeL2 0) - finiteL2 0 {0} (dimCand (seq3 1 0 0) 0)‖ +
        (∑ i ∈ Finset.range (0 + 1), Real.sqrt (∑ x ∈ resSupport 0 {0} {0},
          ‖resBernstein 0 {0} (fun _ => -Complex.I) 1 0 (dimCand (seq3 1 0 0)) i x‖ ^ 2)) / ((0 : ℕ) + 1) := by
  intro h
  have h1 := (dim0_coord _ _).trans h
  rw [dim0_mismatch, expSol_negI, resSupport_dim0] at h1
  have h2 := norm_cexp_sub 1 1 (by linarith [Real.exp_one_gt_d9])
  simp only [Complex.ofReal_one] at h2
  simp [resBernstein, resCoeff, hopApply, dimCand, seq3] at h1
  rw [h2] at h1
  linarith [Real.exp_one_gt_d9]

/-- **Hermitian is needed in RES-D** (`d = 0`, `h(0) = −i`, `t = 2`, `f = v_0 = w_0 = δ_0`, `N = M = 0`): the
corrected centre is `1 + 2 = 3`, the radius `√4 √(4/2) = 2√2`, and `|e² − 3| > 2√2`. -/
theorem bite_dual_hermitian :
    ¬ ‖(∑ x ∈ ({0} : Finset (Fin 0 → ℤ)), (starRingEnd ℂ) (∑ j ∈ Finset.range (0 + 1), dimCand (seq3 1 0 0) j x) *
            (expSol (fun _ => -Complex.I) (lp.single 2 0 1) 2 : (Fin 0 → ℤ) → ℂ) x) -
          ((∑ x ∈ ({0} : Finset (Fin 0 → ℤ)), (starRingEnd ℂ) (∑ j ∈ Finset.range (0 + 1), dimCand (seq3 1 0 0) j x) *
              (∑ k ∈ Finset.range (0 + 1), dimCand (seq3 1 0 0) k x)) +
            (∑ x ∈ ({0} : Finset (Fin 0 → ℤ)), (starRingEnd ℂ) (dimCand (seq3 1 0 0) 0 x) *
              ((lp.single 2 0 1 : LatticeL2 0) x - dimCand (seq3 1 0 0) 0 x)) -
            polyPairing 0 ({0} ∪ resSupport 0 {0} {0}) 0 0 (dimCand (seq3 1 0 0))
              (resCoeff 0 {0} (fun _ => -Complex.I) 2 0 (dimCand (seq3 1 0 0))))‖ ≤
      Real.sqrt (resEnergy 0 {0} (fun _ => -Complex.I) 2 0 {0} (dimCand (seq3 1 0 0))) *
        (‖(lp.single 2 0 1 : LatticeL2 0) - finiteL2 0 {0} (dimCand (seq3 1 0 0) 0)‖ +
          Real.sqrt (resEnergy 0 {0} (fun _ => -Complex.I) 2 0 {0} (dimCand (seq3 1 0 0)) / 2)) := by
  intro h
  have hE : resEnergy 0 {0} (fun _ => -Complex.I) 2 0 {0} (dimCand (seq3 1 0 0)) = 4 := by
    rw [resEnergy, resSupport_dim0]
    norm_num [polyPairing, resCoeff, hopApply, dimCand, seq3]
  rw [hE, dim0_mismatch, resSupport_dim0, Finset.union_self] at h
  simp only [Finset.sum_singleton] at h
  rw [expSol_negI] at h
  have e2 : (7 : ℝ) < Real.exp 2 := by
    have h1 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    nlinarith [Real.exp_one_gt_d9]
  have h2 := norm_cexp_sub 2 3 (by linarith)
  simp only [Complex.ofReal_ofNat] at h2
  have h3 : Real.sqrt 2 < 2 := sqrt_lt_of_lt_sq (by norm_num) (by norm_num)
  have h7 : (1 - Complex.I * 2 * Complex.I : ℂ) = 3 := by
    rw [mul_right_comm, Complex.I_mul_I]
    norm_num
  norm_num [polyPairing, resCoeff, hopApply, dimCand, seq3] at h
  rw [h7, h2] at h
  linarith

/-- **A one-site candidate ending at `1` misses `e^{i}` by more than `1/2`** (`d = 0`, `h(0) = 1`, `t = 1`,
`f = v_0 = δ_0`): any bound `B ≤ 1/2` fails. This is what a residual energy that came out `0` would claim (an entry
`v_{N+1}` read by the residual, the time `t` in place of `s t` at `s = 0`, a division by `N = 0`). -/
theorem bite_dim0 (c v₀ : (Fin 0 → ℤ) → ℂ) (hc : c 0 = 1) (hv : v₀ 0 = 1) (B : ℝ) (hB : B ≤ 1 / 2) :
    ¬ ‖expSol oneH0 (lp.single 2 0 1) 1 - finiteL2 0 {0} c‖ ≤
      ‖(lp.single 2 0 1 : LatticeL2 0) - finiteL2 0 {0} v₀‖ + B := by
  intro h
  have h1 := dim0_err_lower c hc
  rw [dim0_mismatch, hv, sub_self, norm_zero, zero_add] at h
  linarith

/-- **The time is `s t`, not `t`** (`d = 0`, `h(0) = 1`, `t = 1`, `f = v_0 = δ_0`, `N = 0`, `s = 0`): with `u(t)` in
place of `u(s t)` the conclusion would be `‖u(1) − δ_0‖ ≤ 0`. -/
theorem bite_gram_time :
    ¬ ‖expSol oneH0 (lp.single 2 0 1) 1 -
          finiteL2 0 {0} (fun x => ∑ j ∈ Finset.range (0 + 1), ((0 : ℝ) : ℂ) ^ j * dimCand (seq3 1 0 0) j x)‖ ≤
      ‖(lp.single 2 0 1 : LatticeL2 0) - finiteL2 0 {0} (dimCand (seq3 1 0 0) 0)‖ +
        Real.sqrt (0 * resEnergy 0 {0} oneH0 1 0 {0} (dimCand (seq3 1 0 0))) := by
  rw [zero_mul, Real.sqrt_zero]
  exact bite_dim0 _ _ (by simp [dimCand, seq3]) (by simp [dimCand, seq3]) 0 (by norm_num)

/-- **Candidates of the wrong equation are far from `u`** (`d = 0`, `h(0) = 1`, `t = 1`, datum `δ_0`): a candidate
ending at `1 − i` (first order of `u′ = −i H u`) misses `e^{i}` by more than `11/6`, one ending at `2` (first order of
`u′ = H u`) by at least `13/9`. Under the draft their energies are `13/3` and `10/3` (`N = 1`). -/
theorem dim0_err_wrong (c : (Fin 0 → ℤ) → ℂ) :
    (c 0 = 1 - Complex.I → 11 / 6 < ‖expSol oneH0 (lp.single 2 0 1) 1 - finiteL2 0 {0} c‖) ∧
    (c 0 = 2 → 13 / 9 ≤ ‖expSol oneH0 (lp.single 2 0 1) 1 - finiteL2 0 {0} c‖) ∧
    resEnergy 0 {0} oneH0 1 1 {0} (dimCand (seq3 1 (-Complex.I) 0)) = 13 / 3 ∧
    resEnergy 0 {0} oneH0 1 1 {0} (dimCand (seq3 1 1 0)) = 10 / 3 := by
  have h := dim0_coord (expSol oneH0 (lp.single 2 0 1) 1) c
  rw [expSol_one, mul_one] at h
  refine ⟨fun hc => ?_, fun hc => ?_, ?_, ?_⟩
  · rw [hc] at h
    have h1 := (Complex.abs_im_le_norm _).trans h
    have e : (Complex.exp Complex.I - (1 - Complex.I)).im = Real.sin 1 + 1 := by simp [exp_I_parts.2]
    rw [e, abs_of_pos (by linarith [sin_one_gt])] at h1
    linarith [sin_one_gt]
  · rw [hc] at h
    have h1 := (Complex.abs_re_le_norm _).trans h
    have e : (Complex.exp Complex.I - 2).re = Real.cos 1 - 2 := by simp [exp_I_parts.1]
    rw [e, abs_of_neg (by linarith [cos_one_lt])] at h1
    linarith [cos_one_lt]
  · rw [resEnergy, resSupport_dim0]
    norm_num [polyPairing, resCoeff, hopApply, Finset.sum_range_succ, dimCand, seq3, oneH0, Complex.div_ofNat_re]
  · rw [resEnergy, resSupport_dim0]
    norm_num [polyPairing, resCoeff, hopApply, Finset.sum_range_succ, dimCand, seq3, oneH0, Complex.div_ofNat_re]

/-- **RES-B is attained up to the second site** (`S = ∅`, `candR`, `N = 2`, `f = v_0`): the error at the site `2` is
`(3/4) · 5 = 15/4`, the bound `(3/4) √(226/9) ≈ 3.758`; any `B < 15/4` fails (so do exchanged binomials, whose
bound is `(1/2) √(226/9) ≈ 2.506`). -/
theorem bite_bernstein_sharp (B : ℝ) (hB : B < 15 / 4) :
    ¬ ‖dataF - finiteL2 1 twoT (fun x => ∑ j ∈ Finset.range (2 + 1), candR j x)‖ ≤
      ‖dataF - finiteL2 1 twoT (candR 0)‖ + B := by
  intro h
  have h1 := (two_err _ (((3 / 4 : ℝ) : ℂ) * (3 + 4 * Complex.I)) (by
    simp [Finset.sum_range_succ, candR, twoSite_A, seq3]
    ring)).trans h
  rw [dataF_mismatch _ cand_zero.2.2, zero_add, norm_real_mul_three_four, abs_of_pos (by norm_num)] at h1
  linarith

/-- The linear candidate with a small slope (`N = 1`): `v_0 = (2 − i, −1 + 2i)`, `v_1 = c/10 = ((3 + 4i)/10, i/30)`. -/
noncomputable def candS : ℕ → (Fin 1 → ℤ) → ℂ := fun j =>
  twoSite (seq3 (2 - Complex.I) ((3 + 4 * Complex.I) / 10) 0 j) (seq3 (-1 + 2 * Complex.I) (Complex.I / 30) 0 j)

theorem candS_supp : ∀ (j : ℕ) (x : Fin 1 → ℤ), x ∉ twoT → candS j x = 0 := twoSite_supp _ _

/-- **The Bernstein norms are norms, not their squares** (`S = ∅`, `candS`, `N = 1`, `f = v_0`): `b_0 = b_1 = c/10`
with `Σ_x |b_i(x)|² = 113/450 ≈ 0.251`; the error at the site `2` is `1/2`, so any `B < 1/2` fails, in particular the
mean `113/450` of the squares; the mean of the norms is `√(113/450) ≈ 0.5011`. -/
theorem bite_bernstein_root :
    (∑ x ∈ resSupport 1 ∅ twoT, ‖resBernstein 1 ∅ hermH1 7 1 candS 0 x‖ ^ 2 = 113 / 450 ∧
      ∑ x ∈ resSupport 1 ∅ twoT, ‖resBernstein 1 ∅ hermH1 7 1 candS 1 x‖ ^ 2 = 113 / 450) ∧
    ∀ B : ℝ, B < 1 / 2 → ¬ ‖dataF - finiteL2 1 twoT (fun x => ∑ j ∈ Finset.range (1 + 1), candS j x)‖ ≤
      ‖dataF - finiteL2 1 twoT (candS 0)‖ + B := by
  refine ⟨⟨?_, ?_⟩, fun B hB h => ?_⟩
  · simp [resSupport, sum_twoT_real, resBernstein, resCoeff, hopApply, candS, twoSite_A,
      twoSite_B, seq3, Complex.sq_norm, Complex.normSq_apply, Complex.div_ofNat_re, Complex.div_ofNat_im]
    norm_num
  · simp [resSupport, sum_twoT_real, resBernstein, resCoeff, hopApply, candS, twoSite_A,
      twoSite_B, seq3, Complex.sq_norm, Complex.normSq_apply, Complex.div_ofNat_re, Complex.div_ofNat_im]
    norm_num
  · have h1 := (two_err _ (((1 / 10 : ℝ) : ℂ) * (3 + 4 * Complex.I)) (by
      simp [Finset.sum_range_succ, candS, twoSite_A, seq3]
      ring)).trans h
    rw [dataF_mismatch _ (by simp [candS, seq3]), zero_add, norm_real_mul_three_four,
      abs_of_pos (by norm_num)] at h1
    linarith

/-- **The parts of RES-D's corrected centre on closed data** (`S = ∅`, `M = 0`, `N = 2`, `candR`, `dualW`, datum
`dataG`): `⟨g, f⟩ = 2 − 4i`, `⟨g, V(1)⟩ = 33/4 − (13/2) i`, `⟨w_0, f − v_0⟩ = 2 + i`, pairing `33/4 − (3/2) i`;
the first is the second plus the third minus the fourth, and no other combination of signs or omission. -/
theorem dual_parts_empty :
    (∑ x ∈ twoT', (starRingEnd ℂ) (∑ j ∈ Finset.range (0 + 1), dualW j x) * (dataG : (Fin 1 → ℤ) → ℂ) x) =
      2 - 4 * Complex.I ∧
    (∑ x ∈ twoT', (starRingEnd ℂ) (∑ j ∈ Finset.range (0 + 1), dualW j x) *
      (∑ k ∈ Finset.range (2 + 1), candR k x)) = 33 / 4 - 13 / 2 * Complex.I ∧
    (∑ x ∈ twoT', (starRingEnd ℂ) (dualW 0 x) * ((dataG : (Fin 1 → ℤ) → ℂ) x - candR 0 x)) = 2 + Complex.I ∧
    polyPairing 1 (twoT' ∪ resSupport 1 ∅ twoT) 0 2 dualW (resCoeff 1 ∅ hermH1 7 2 candR) =
      33 / 4 - 3 / 2 * Complex.I := by
  rw [resSupport_empty]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [sum_twoT', dualW, twoSite'_A, twoSite'_C, seq3, dataG_apply.1, dataG_apply.2, map_ofNat, Complex.ext_iff]
    norm_num
  · simp [sum_twoT', Finset.sum_range_succ, dualW, candR, twoSite_A, twoSite_C, twoSite'_A, twoSite'_C, seq3,
      map_ofNat, Complex.ext_iff]
    norm_num
  · simp [sum_twoT', dualW, candR, twoSite_A, twoSite_C, twoSite'_A, twoSite'_C, seq3, dataG_apply.1,
      dataG_apply.2, map_ofNat, Complex.ext_iff]
  · simp [polyPairing, resCoeff, hopApply, sum_twoT'_union, Finset.sum_range_succ, dualW, candR, twoSite_A,
      twoSite_B, twoSite_C, twoSite'_A, twoSite'_B, twoSite'_C, seq3, map_ofNat, Complex.ext_iff]
    norm_num

/-- **The defect of the corrected centre with a mismatch** (`S = ∅`, `M = 1`, `N = 0`, `candL`, `dualW`, datum
`dataG`): `⟨g, u(t)⟩` minus the centre is `⟨w_1, f − v_0⟩ = i/2`, of modulus `1/2`; the radius is
`√(13/36) · (1 + 0) ≈ 0.601`. Without `‖f − v_0‖` the radius would be `0`; with `D` in place of `√D` it would be
`13/36 < 1/2`. -/
theorem dual_defect_empty :
    (∑ x ∈ twoT', (starRingEnd ℂ) (∑ j ∈ Finset.range (1 + 1), dualW j x) * (dataG : (Fin 1 → ℤ) → ℂ) x) -
      ((∑ x ∈ twoT', (starRingEnd ℂ) (∑ j ∈ Finset.range (1 + 1), dualW j x) *
          (∑ k ∈ Finset.range (0 + 1), candL k x)) +
        (∑ x ∈ twoT', (starRingEnd ℂ) (dualW 0 x) * ((dataG : (Fin 1 → ℤ) → ℂ) x - candL 0 x)) -
        polyPairing 1 (twoT' ∪ resSupport 1 ∅ twoT) 1 0 dualW (resCoeff 1 ∅ hermH1 7 0 candL)) = Complex.I / 2 := by
  rw [resSupport_empty]
  simp [polyPairing, resCoeff, hopApply, sum_twoT', Finset.sum_range_succ, dualW, candL, twoSite_A,
    twoSite_C, twoSite'_A, twoSite'_C, seq3, dataG_apply.1, dataG_apply.2, map_ofNat]
  ring

/-- `|i/2| = 1/2`. -/
theorem norm_I_div_two : ‖Complex.I / 2‖ = 1 / 2 := by
  rw [norm_div, Complex.norm_I, Complex.norm_ofNat]

/-- **The centre of RES-D on one site with dynamics, wrong variants** (`d = 0`, `h(0) = 1`, `t = 1`, datum `i δ_0`,
dual candidate `1 + s i`; the radius is `√(1/3)`): with `Σ_j w_j` in place of `w_0` in the mismatch term the defect is
`|(1 − i) i (e^{i} − 1)| > 1`; with the conjugate on `u` instead of `g` it is `|(1 + i) conj(e^{i} i) − i| > 1`. -/
theorem dual_dim0_wrong :
    1 < ‖(1 - Complex.I) * (Complex.exp Complex.I * Complex.I) - (1 - Complex.I) * Complex.I‖ ∧
      1 < ‖(1 + Complex.I) * (starRingEnd ℂ) (Complex.exp Complex.I * Complex.I) - Complex.I‖ ∧
      Real.sqrt (1 / 3) < 1 := by
  refine ⟨?_, ?_, sqrt_lt_of_lt_sq (by norm_num) (by norm_num)⟩
  · have h := Complex.abs_re_le_norm
      ((1 - Complex.I) * (Complex.exp Complex.I * Complex.I) - (1 - Complex.I) * Complex.I)
    have e : ((1 - Complex.I) * (Complex.exp Complex.I * Complex.I) - (1 - Complex.I) * Complex.I).re =
        Real.cos 1 - Real.sin 1 - 1 := by
      simp [exp_I_parts.1, exp_I_parts.2]
      ring
    rw [e, abs_of_neg (by linarith [sin_one_gt, cos_one_lt])] at h
    linarith [sin_one_gt, cos_one_lt]
  · have h := Complex.abs_im_le_norm ((1 + Complex.I) * (starRingEnd ℂ) (Complex.exp Complex.I * Complex.I) - Complex.I)
    have e : ((1 + Complex.I) * (starRingEnd ℂ) (Complex.exp Complex.I * Complex.I) - Complex.I).im =
        -(Real.cos 1 + Real.sin 1 + 1) := by
      simp [exp_I_parts.1, exp_I_parts.2]
      ring
    rw [e, abs_of_neg (by linarith [sin_one_gt, Real.cos_one_pos])] at h
    linarith [sin_one_gt, Real.cos_one_pos]

/-- **The prose's example** (item 2): for `S = {e, −e}`, `h = 1` the constant candidate `δ_0` has `E = 2 t²`. -/
theorem resEnergy_pm_delta0 (t : ℝ) : resEnergy 1 pmS pmH t 0 {0} (fun _ => siteDelta 1 0) = 2 * t ^ 2 := by
  rw [resEnergy_delta0, sum_norm_sq_values.2.2]
  ring

/-- **`E ≥ 0` on the closed data of this file** (in general this is part of what a proof of RES-G shows; here it is
read off the values): the two-site candidates with `S = ∅` and at `t = 0`, the one-site Taylor candidates at every
real `t` and complex `a`, the Taylor candidate on `{e, −e}` at every real `t`, the constant candidate `δ_0` for every
`d`, `S`, `h`, `t`. -/
theorem resEnergy_nonneg_data (a : ℂ) (t : ℝ) (d : ℕ) (S : Finset (Fin d → ℤ)) (h : (Fin d → ℤ) → ℂ) :
    0 ≤ resEnergy 1 ∅ hermH1 7 1 twoT candL ∧ 0 ≤ resEnergy 1 ∅ hermH1 7 2 twoT candQ ∧
      0 ≤ resEnergy 1 ∅ hermH1 (-5) 2 twoT candR ∧ 0 ≤ resEnergy 1 hermS1 hermH1 0 2 twoT candQ ∧
      0 ≤ resEnergy 0 {0} oneH0 t 2 {0} (dimCand (seq3 a (Complex.I * t * a) (((-(t ^ 2) / 2 : ℝ) : ℂ) * a))) ∧
      0 ≤ resEnergy 1 pmS pmH t 1 pmT (pmCand t) ∧ 0 ≤ resEnergy d S h t 0 {0} (fun _ => siteDelta d 0) := by
  rw [resEnergy_empty_values.1, resEnergy_empty_values.2.1, resEnergy_empty_values.2.2.1,
    resEnergy_time_zero_herm1, (resEnergy_dim0_values a t).2.1, resEnergy_pmCand, resEnergy_delta0]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by positivity, by positivity, ?_⟩
  exact mul_nonneg (sq_nonneg t) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- **RES-G for the Taylor candidate, a number** (`gram_taylor_pm` at `t = 1/10`, `s = 1`):
`‖u(1/10) − (δ_0 + (i/10)(δ_e + δ_{−e}))‖ ≤ 3/200` in `ℓ²(ℤ)`; the trivial bound is `2`, and FRG-T gives `1/50` at
each site separately. -/
theorem gram_taylor_pm_tenth (hG : ResidualGramStatement) (u : ℝ → LatticeL2 1)
    (hu : IsFiniteRangeSolution 1 pmS pmH (lp.single 2 0 1) u) :
    ‖u (1 * (1 / 10)) - finiteL2 1 pmT (fun x => pm0 (x 0) + (1 : ℝ) * (Complex.I * (1 / 10 : ℝ) * pm1 (x 0)))‖ ≤
      3 / 200 := by
  have h := gram_taylor_pm hG u hu (1 / 10) 1 zero_le_one le_rfl
  have h2 : Real.sqrt (1 * (2 * (1 / 10 : ℝ) ^ 4)) < 3 / 200 := sqrt_lt_of_lt_sq (by norm_num) (by norm_num)
  linarith

end OscInt.API.GlobalResidualSanity
