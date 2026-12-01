/-
Copyright (c) 2026 Thomas Falk III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Falk III
SPDX-License-Identifier: Apache-2.0
-/
import Blueprint.ChebPropagation

/-! # Batch CHEB, parts X1 and C2: the Gaussian-integer recurrence and the parity of `c_n` (route `docs/proof-CHEB.md`)

X1 (`chebIntFacts`, CHEB-X, no Hermitian hypothesis): with `h = c/D` on `S` and `D > 0` the scale is `R = R'/D`, so
`chebStep g x = (Σ_{z ∈ S'} c(z) g(x − z)) / R'`; a two-step induction on `n` over the three cases of `chebApply` and
`gaussCheb` gives `chebApply n δ_y x = B_n(x)/R'^n` (as P-walk). C2 (`chebParityFacts`): a term of `chebCoeff a M n`
with `j − n` even has `j ≡ n (mod 2)`, and `(ia)^j` times a real number is real for even `j`, imaginary for odd `j`.
-/

namespace OscInt.ChebPropagationAux

open OscInt.Statements OscInt.Blueprint.ChebPropagation

/-- **X1** `R = R'/D` whenever `h = c/D` on `S` and `D > 0`. -/
theorem x1_scale {d : ℕ} {S : Finset (Fin d → ℤ)} {h : (Fin d → ℤ) → ℂ} {c : (Fin d → ℤ) → GaussianInt} {D : ℕ}
    (hD : 0 < D) (hc : ∀ z ∈ S, h z = GaussianInt.toComplex (c z) / (D : ℂ)) :
    chebScale d S h = (gaussChebScale d S c : ℝ) / (D : ℝ) := by
  rw [chebScale, gaussChebScale, Int.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun z hz => ?_
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  rw [hc z (Finset.mem_filter.1 hz).1, GaussianInt.toComplex_def]
  have e1 : ((↑(c z).re + ↑(c z).im * Complex.I) / (D : ℂ)).re = ((c z).re : ℝ) / D := by
    rw [show (D : ℂ) = ((D : ℝ) : ℂ) by norm_cast, Complex.div_ofReal_re]
    simp
  have e2 : ((↑(c z).re + ↑(c z).im * Complex.I) / (D : ℂ)).im = ((c z).im : ℝ) / D := by
    rw [show (D : ℂ) = ((D : ℝ) : ℂ) by norm_cast, Complex.div_ofReal_im]
    simp
  rw [e1, e2, abs_div, abs_div, abs_of_pos hD', ← add_div]
  push_cast
  rfl

/-- **X1** With `h = c/D` on `S`, `D > 0`, `R' > 0`: `chebStep g x = (Σ_{z ∈ S'} c(z) g(x − z)) / R'`. -/
theorem x1_step {d : ℕ} {S : Finset (Fin d → ℤ)} {h : (Fin d → ℤ) → ℂ} {c : (Fin d → ℤ) → GaussianInt} {D : ℕ}
    (hD : 0 < D) (hc : ∀ z ∈ S, h z = GaussianInt.toComplex (c z) / (D : ℂ)) (hR : 0 < gaussChebScale d S c)
    (g : (Fin d → ℤ) → ℂ) (x : Fin d → ℤ) :
    chebStep d S h g x =
      (∑ z ∈ S.filter (· ≠ 0), GaussianInt.toComplex (c z) * g (x - z)) / (gaussChebScale d S c : ℂ) := by
  have hD' : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
  have hR' : (gaussChebScale d S c : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hR.ne'
  have e : ∀ z ∈ S.filter (· ≠ 0), h z * g (x - z) = GaussianInt.toComplex (c z) * g (x - z) / (D : ℂ) := by
    intro z hz
    rw [hc z (Finset.mem_filter.1 hz).1]
    ring
  rw [chebStep, x1_scale hD hc, hopApply, Finset.sum_congr rfl e, ← Finset.sum_div]
  push_cast
  field_simp

/-- **X1** One off-diagonal step on a function of the form `G/R'^k` gives `(Σ_{z ∈ S'} c(z) G(x − z))/R'^{k+1}`. -/
theorem x1_step_num {d : ℕ} {S : Finset (Fin d → ℤ)} {h : (Fin d → ℤ) → ℂ} {c : (Fin d → ℤ) → GaussianInt}
    {D : ℕ} (hD : 0 < D) (hc : ∀ z ∈ S, h z = GaussianInt.toComplex (c z) / (D : ℂ))
    (hR : 0 < gaussChebScale d S c) (k : ℕ) (g : (Fin d → ℤ) → ℂ) (G : (Fin d → ℤ) → GaussianInt)
    (hg : ∀ w, g w = GaussianInt.toComplex (G w) / (gaussChebScale d S c : ℂ) ^ k) (x : Fin d → ℤ) :
    chebStep d S h g x =
      GaussianInt.toComplex (∑ z ∈ S.filter (· ≠ 0), c z * G (x - z)) / (gaussChebScale d S c : ℂ) ^ (k + 1) := by
  have hR' : (gaussChebScale d S c : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hR.ne'
  rw [x1_step hD hc hR, map_sum, Finset.sum_div, Finset.sum_div]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [hg, map_mul, pow_succ]
  field_simp

/-- **X1** CHEB-X: `(T_n(𝒮) δ_y)(x) = B_n(x)/R'^n` for `h = c/D` on `S`, `D > 0`, `R' > 0`. -/
theorem chebIntFacts : OscInt.Blueprint.ChebPropagation.ChebIntFacts := by
  intro d S h c D hD hc hR y
  have hR' : (gaussChebScale d S c : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hR.ne'
  have key : ∀ n : ℕ,
      (∀ x, chebApply d S h n (siteDelta d y) x =
        GaussianInt.toComplex (gaussCheb d S c y n x) / ((gaussChebScale d S c : ℂ) ^ n)) ∧
      (∀ x, chebApply d S h (n + 1) (siteDelta d y) x =
        GaussianInt.toComplex (gaussCheb d S c y (n + 1) x) / ((gaussChebScale d S c : ℂ) ^ (n + 1))) := by
    intro n
    induction n with
    | zero =>
      have h0 : ∀ x, chebApply d S h 0 (siteDelta d y) x =
          GaussianInt.toComplex (gaussCheb d S c y 0 x) / ((gaussChebScale d S c : ℂ) ^ 0) := by
        intro x
        by_cases hxy : x = y <;> simp [chebApply, gaussCheb, siteDelta, hxy]
      refine ⟨h0, fun x => ?_⟩
      have e := x1_step_num hD hc hR 0 (siteDelta d y) (gaussCheb d S c y 0) h0 x
      simpa [chebApply, gaussCheb] using e
    | succ n ih =>
      refine ⟨ih.2, fun x => ?_⟩
      have e := x1_step_num hD hc hR (n + 1) (chebApply d S h (n + 1) (siteDelta d y))
        (gaussCheb d S c y (n + 1)) ih.2 x
      show chebApply d S h (n + 2) (siteDelta d y) x =
        GaussianInt.toComplex (gaussCheb d S c y (n + 2) x) / ((gaussChebScale d S c : ℂ) ^ (n + 2))
      rw [chebApply, gaussCheb]
      simp only
      rw [e, ih.1 x, map_sub, map_mul, map_mul, map_pow, map_intCast, map_ofNat]
      field_simp
      ring
  exact fun n x => (key n).1 x

/-- **C2** A term of `c_n` is `(ia)^j` times a real number. -/
theorem c2_term (a : ℝ) (j p q : ℕ) :
    (Complex.I * (a : ℂ)) ^ j / (j.factorial : ℂ) * (p : ℂ) * (q : ℂ) / (2 : ℂ) ^ j =
      (Complex.I * (a : ℂ)) ^ j * ((1 / (j.factorial : ℝ) * p * q / 2 ^ j : ℝ) : ℂ) := by
  push_cast
  ring

/-- **C2** `(ia)^j` is real for even `j`. -/
theorem c2_im_even (a : ℝ) {j : ℕ} (hj : Even j) : ((Complex.I * (a : ℂ)) ^ j).im = 0 := by
  obtain ⟨k, rfl⟩ := hj
  have e : (Complex.I * (a : ℂ)) ^ (k + k) = (((-1) ^ k * a ^ (k + k) : ℝ) : ℂ) := by
    rw [mul_pow, ← two_mul, pow_mul, Complex.I_sq]
    push_cast
    ring
  rw [e, Complex.ofReal_im]

/-- **C2** `(ia)^j` is purely imaginary for odd `j`. -/
theorem c2_re_odd (a : ℝ) {j : ℕ} (hj : Odd j) : ((Complex.I * (a : ℂ)) ^ j).re = 0 := by
  obtain ⟨k, rfl⟩ := hj
  have e : (Complex.I * (a : ℂ)) ^ (2 * k + 1) = Complex.I * (((-1) ^ k * a ^ (2 * k + 1) : ℝ) : ℂ) := by
    rw [mul_pow, pow_succ, pow_mul, Complex.I_sq]
    push_cast
    ring
  rw [e, Complex.I_mul_re, Complex.ofReal_im, neg_zero]

/-- **C2** `c_n(a, M)` is real for even `n` and purely imaginary for odd `n`. -/
theorem chebParityFacts : OscInt.Blueprint.ChebPropagation.ChebParityFacts := by
  intro a M n
  have hsplit : ∀ j ∈ Finset.Icc n M, j = (j - n) + n := fun j hj =>
    (Nat.sub_add_cancel (Finset.mem_Icc.1 hj).1).symm
  constructor
  · intro hn
    rw [chebCoeff, Complex.im_sum]
    refine Finset.sum_eq_zero fun j hj => ?_
    by_cases hjn : Even (j - n)
    · have hje : Even j := by
        rw [hsplit j hj]
        exact hjn.add hn
      rw [ite_eq_left hjn, c2_term, Complex.im_mul_ofReal, c2_im_even a hje, zero_mul]
    · rw [ite_eq_right hjn, Complex.zero_im]
  · intro hn
    rw [chebCoeff, Complex.re_sum]
    refine Finset.sum_eq_zero fun j hj => ?_
    by_cases hjn : Even (j - n)
    · have hjo : Odd j := by
        rw [hsplit j hj]
        exact hjn.add_odd hn
      rw [ite_eq_left hjn, c2_term, Complex.re_mul_ofReal, c2_re_odd a hjo, zero_mul]
    · rw [ite_eq_right hjn, Complex.zero_re]

end OscInt.ChebPropagationAux
