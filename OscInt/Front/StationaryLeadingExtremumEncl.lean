/-
Copyright (c) 2026 Thomas Falk III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Falk III
SPDX-License-Identifier: Apache-2.0
-/
import Blueprint.StationaryLeadingExtremum
import OscInt.Front.StationaryLeadingSharpFinal

/-!
# Batch SPLX, parts X4 and X5: enclosures of `κ₊, κ₁, κ₂` and the signs of `G₁`, `G₂`

Route `docs/proof-SPLX.md`, X4 and X5. At a rational `x ∈ [0, 4]`, the Taylor enclosure of SPL-N (`splnTaylor`), the
bracket of `√π` and the series enclosures X3 give rational centres `P₀, P₁, P₂` and radii `r₀, r₁, r₂` with
`‖κ₊(x) − P₀‖ ≤ r₀`, `‖κ₁(x) − P₁‖ ≤ r₁`, `‖κ₂(x) − P₂‖ ≤ r₂`; these bound `G₁(a)`, `G₁(b)` (X4). On `[8/5, 33/20]`
mean-value bounds from the point `13/8` bound `G₂` (X5). The rational inequalities are decided by the kernel.
-/

namespace OscInt.SPLXAux

open OscInt.Statements OscInt.Blueprint.StationaryLeading OscInt.Blueprint.SPLN OscInt.Blueprint.SPLX
open OscInt.SPLNAux OscInt.StationaryLeadingAux

/-! ### Rational data -/

/-- `(x²/2)ⁿ/n!` over `ℚ`. -/
def splxE_tq (n : ℕ) (x : ℚ) : ℚ := (x ^ 2 / 2) ^ n / (n.factorial : ℚ)

/-- `x^{2n+1}/(2ⁿ n! (2n + 1))` over `ℚ`. -/
def splxE_uq (n : ℕ) (x : ℚ) : ℚ := x ^ (2 * n + 1) / (2 ^ n * (n.factorial : ℚ) * (2 * n + 1))

/-- Real part of the `E` polynomial, in blocks of four. -/
def splxE_ERq (x : ℚ) : ℕ → ℚ
  | 0 => 0
  | k + 1 => splxE_ERq x k + (splxE_tq (4 * k) x - splxE_tq (4 * k + 2) x)

/-- Imaginary part of the `E` polynomial, in blocks of four. -/
def splxE_EIq (x : ℚ) : ℕ → ℚ
  | 0 => 0
  | k + 1 => splxE_EIq x k + (splxE_tq (4 * k + 1) x - splxE_tq (4 * k + 3) x)

/-- Real part of the `F` polynomial, in blocks of four. -/
def splxE_FRq (x : ℚ) : ℕ → ℚ
  | 0 => 0
  | k + 1 => splxE_FRq x k + (splxE_uq (4 * k) x - splxE_uq (4 * k + 2) x)

/-- Imaginary part of the `F` polynomial, in blocks of four. -/
def splxE_FIq (x : ℚ) : ℕ → ℚ
  | 0 => 0
  | k + 1 => splxE_FIq x k + (splxE_uq (4 * k + 1) x - splxE_uq (4 * k + 3) x)

/-- The `E` series radius `2 (x²/2)³²/32!`. -/
def splxE_eE (x : ℚ) : ℚ := 2 * (x ^ 2 / 2) ^ 32 / (Nat.factorial 32 : ℚ)

/-- The `F` series radius `2 x⁶⁵/(2³² 32! 65)`. -/
def splxE_eF (x : ℚ) : ℚ := 2 * x ^ 65 / (2 ^ 32 * (Nat.factorial 32 : ℚ) * 65)

/-- `h_s = (s₁ − s₀)/2`. -/
def splxE_hs : ℚ := (splnC_s1 - splnC_s0) / 2

/-- `Re P₀`, the kernel centre at `s_m`. -/
def splxE_P0re (x : ℚ) : ℚ := splnC_re splnC_sm x

/-- `Im P₀`. -/
def splxE_P0im (x : ℚ) : ℚ := splnC_im splnC_sm x

/-- `r₀ = 2 I₃₂(x) + h_s x²/2`. -/
def splxE_r0 (x : ℚ) : ℚ := 2 * splnC_Iq 32 x + splxE_hs * x ^ 2 / 2

/-- `Re P₂ = −s_m/2 + Im F_x`. -/
def splxE_P2re (x : ℚ) : ℚ := -splnC_sm / 2 + splxE_FIq x 8

/-- `Im P₂ = s_m/2 − Re F_x`. -/
def splxE_P2im (x : ℚ) : ℚ := splnC_sm / 2 - splxE_FRq x 8

/-- `r₂ = e_F(x) + h_s`. -/
def splxE_r2 (x : ℚ) : ℚ := splxE_eF x + splxE_hs

/-- `Re P₁ = Re E_x + x Re P₂`. -/
def splxE_P1re (x : ℚ) : ℚ := splxE_ERq x 8 + x * splxE_P2re x

/-- `Im P₁ = Im E_x + x Im P₂`. -/
def splxE_P1im (x : ℚ) : ℚ := splxE_EIq x 8 + x * splxE_P2im x

/-- `r₁ = e_E(x) + x r₂`. -/
def splxE_r1 (x : ℚ) : ℚ := splxE_eE x + x * splxE_r2 x

/-- The centre `2 Re(conj P₀ · P₁)` of `G₁(x)`. -/
def splxE_G1c (x : ℚ) : ℚ := 2 * (splxE_P0re x * splxE_P1re x + splxE_P0im x * splxE_P1im x)

/-- The radius `2(r₀(|P₁|₁ + r₁) + |P₀|₁ r₁)` of `G₁(x)`. -/
def splxE_G1e (x : ℚ) : ℚ :=
  2 * (splxE_r0 x * (|splxE_P1re x| + |splxE_P1im x| + splxE_r1 x) + (|splxE_P0re x| + |splxE_P0im x|) * splxE_r1 x)

/-- `a = 446566817477/2³⁸`. -/
def splxE_a : ℚ := 446566817477 / 274877906944

/-- `b = 1116417043693/(5·2³⁷)`. -/
def splxE_b : ℚ := 1116417043693 / 687194767360

/-- The two sign tests of X4: `G₁c(a) − G₁e(a) > 0` and `G₁c(b) + G₁e(b) < 0`. -/
def splxE_signOK : Bool :=
  decide (0 < splxE_G1c splxE_a - splxE_G1e splxE_a) && decide (splxE_G1c splxE_b + splxE_G1e splxE_b < 0)

/-- The kernel evaluates the two sign tests. -/
theorem splxE_signOK_true : splxE_signOK = true := by decide +kernel

/-- `m = 13/8`, the centre of `[8/5, 33/20]`. -/
def splxE_m : ℚ := 13 / 8

/-- `K₁ = |P₁(m)|₁ + r₁(m) + (5/4) h` with `h = 1/40`. -/
def splxE_K1 : ℚ := |splxE_P1re splxE_m| + |splxE_P1im splxE_m| + splxE_r1 splxE_m + 5 / 4 * (1 / 40)

/-- `|P₀(m)|₁ + r₀(m)`. -/
def splxE_k0m : ℚ := |splxE_P0re splxE_m| + |splxE_P0im splxE_m| + splxE_r0 splxE_m

/-- The upper bound `Re(conj P₀ P₂) + r₀(|P₂|₁ + r₂) + |P₀|₁ r₂` of `Re(conj κ₊ κ₂)(m)`. -/
def splxE_reM : ℚ :=
  (splxE_P0re splxE_m * splxE_P2re splxE_m + splxE_P0im splxE_m * splxE_P2im splxE_m) +
    (splxE_r0 splxE_m * (|splxE_P2re splxE_m| + |splxE_P2im splxE_m| + splxE_r2 splxE_m) +
      (|splxE_P0re splxE_m| + |splxE_P0im splxE_m|) * splxE_r2 splxE_m)

/-- `G2_cell_upper(13/8, 1/40) = 2(K₁² + U_m + K₁ h (5/4) + (|P₀(m)|₁ + r₀(m)) h)`. -/
def splxE_G2up : ℚ :=
  2 * (splxE_K1 ^ 2 + splxE_reM + splxE_K1 * (1 / 40) * (5 / 4) + splxE_k0m * (1 / 40))

/-- The kernel evaluates the curvature test. -/
theorem splxE_G2up_neg : decide (splxE_G2up < 0) = true := by decide +kernel

/-! ### Cast lemmas: the polynomials of `E` and `F` -/

/-- `(x²/2)ⁿ/n!` over `ℝ`. -/
noncomputable def splxE_t (n : ℕ) (x : ℝ) : ℝ := (x ^ 2 / 2) ^ n / (n.factorial : ℝ)

/-- `x^{2n+1}/(2ⁿ n! (2n + 1))` over `ℝ`. -/
noncomputable def splxE_u (n : ℕ) (x : ℝ) : ℝ := x ^ (2 * n + 1) / (2 ^ n * (n.factorial : ℝ) * (2 * n + 1))

/-- The cast of `splxE_tq`. -/
theorem splxE_tq_cast (n : ℕ) (x : ℚ) : ((splxE_tq n x : ℚ) : ℝ) = splxE_t n x := by
  simp only [splxE_tq, splxE_t]
  push_cast
  ring

/-- The cast of `splxE_uq`. -/
theorem splxE_uq_cast (n : ℕ) (x : ℚ) : ((splxE_uq n x : ℚ) : ℝ) = splxE_u n x := by
  simp only [splxE_uq, splxE_u]
  push_cast
  ring

/-- The cast of `splxE_ERq`. -/
theorem splxE_ERq_cast (x : ℚ) (n : ℕ) :
    ((splxE_ERq x n : ℚ) : ℝ) = ∑ k ∈ Finset.range n, (splxE_t (4 * k) x - splxE_t (4 * k + 2) x) := by
  induction n with
  | zero => simp [splxE_ERq]
  | succ n ih =>
    rw [splxE_ERq, Finset.sum_range_succ, ← ih, Rat.cast_add, Rat.cast_sub, splxE_tq_cast, splxE_tq_cast]

/-- The cast of `splxE_EIq`. -/
theorem splxE_EIq_cast (x : ℚ) (n : ℕ) :
    ((splxE_EIq x n : ℚ) : ℝ) = ∑ k ∈ Finset.range n, (splxE_t (4 * k + 1) x - splxE_t (4 * k + 3) x) := by
  induction n with
  | zero => simp [splxE_EIq]
  | succ n ih =>
    rw [splxE_EIq, Finset.sum_range_succ, ← ih, Rat.cast_add, Rat.cast_sub, splxE_tq_cast, splxE_tq_cast]

/-- The cast of `splxE_FRq`. -/
theorem splxE_FRq_cast (x : ℚ) (n : ℕ) :
    ((splxE_FRq x n : ℚ) : ℝ) = ∑ k ∈ Finset.range n, (splxE_u (4 * k) x - splxE_u (4 * k + 2) x) := by
  induction n with
  | zero => simp [splxE_FRq]
  | succ n ih =>
    rw [splxE_FRq, Finset.sum_range_succ, ← ih, Rat.cast_add, Rat.cast_sub, splxE_uq_cast, splxE_uq_cast]

/-- The cast of `splxE_FIq`. -/
theorem splxE_FIq_cast (x : ℚ) (n : ℕ) :
    ((splxE_FIq x n : ℚ) : ℝ) = ∑ k ∈ Finset.range n, (splxE_u (4 * k + 1) x - splxE_u (4 * k + 3) x) := by
  induction n with
  | zero => simp [splxE_FIq]
  | succ n ih =>
    rw [splxE_FIq, Finset.sum_range_succ, ← ih, Rat.cast_add, Rat.cast_sub, splxE_uq_cast, splxE_uq_cast]

/-- A 32-term sum `Σ iʲ f(j)` split into real and imaginary parts. -/
theorem splxE_sum32 (f : ℕ → ℝ) : ∑ j ∈ Finset.range 32, Complex.I ^ j * (f j : ℂ) =
    ((∑ k ∈ Finset.range 8, (f (4 * k) - f (4 * k + 2)) : ℝ) : ℂ) +
      Complex.I * ((∑ k ∈ Finset.range 8, (f (4 * k + 1) - f (4 * k + 3)) : ℝ) : ℂ) := by
  rw [show 32 = 4 * 8 from rfl, splnC_sum4, Complex.ofReal_sum, Complex.ofReal_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [pow_add, pow_mul, Complex.I_pow_four, one_pow, one_mul, pow_one, Complex.I_sq,
    Complex.I_pow_three]
  push_cast
  ring

/-- `Epoly(x) = Re E_x + i Im E_x` with the rational parts. -/
theorem splxE_Epoly_eq (x : ℚ) :
    splxEpoly x = (((splxE_ERq x 8 : ℚ) : ℝ) : ℂ) + Complex.I * (((splxE_EIq x 8 : ℚ) : ℝ) : ℂ) := by
  have h : splxEpoly x = ∑ j ∈ Finset.range 32, Complex.I ^ j * (splxE_t j x : ℂ) := by
    unfold splxEpoly
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [splxE_t, mul_pow]
    push_cast
    ring
  rw [h, splxE_sum32, splxE_ERq_cast, splxE_EIq_cast]

/-- `Fpoly(x) = Re F_x + i Im F_x` with the rational parts. -/
theorem splxE_Fpoly_eq (x : ℚ) :
    splxFpoly x = (((splxE_FRq x 8 : ℚ) : ℝ) : ℂ) + Complex.I * (((splxE_FIq x 8 : ℚ) : ℝ) : ℂ) := by
  have h : splxFpoly x = ∑ j ∈ Finset.range 32, Complex.I ^ j * (splxE_u j x : ℂ) := rfl
  rw [h, splxE_sum32, splxE_FRq_cast, splxE_FIq_cast]

/-! ### The enclosures of `κ₊`, `κ₂`, `κ₁` at a rational point -/

/-- The complex centre `P₀`. -/
noncomputable def splxE_P0 (x : ℚ) : ℂ := ⟨(splxE_P0re x : ℝ), (splxE_P0im x : ℝ)⟩

/-- The complex centre `P₁`. -/
noncomputable def splxE_P1 (x : ℚ) : ℂ := ⟨(splxE_P1re x : ℝ), (splxE_P1im x : ℝ)⟩

/-- The complex centre `P₂`. -/
noncomputable def splxE_P2 (x : ℚ) : ℂ := ⟨(splxE_P2re x : ℝ), (splxE_P2im x : ℝ)⟩

/-- `Re P₀`. -/
theorem splxE_P0_re (x : ℚ) : (splxE_P0 x).re = (splxE_P0re x : ℝ) := rfl

/-- `Im P₀`. -/
theorem splxE_P0_im (x : ℚ) : (splxE_P0 x).im = (splxE_P0im x : ℝ) := rfl

/-- `Re P₁`. -/
theorem splxE_P1_re (x : ℚ) : (splxE_P1 x).re = (splxE_P1re x : ℝ) := rfl

/-- `Im P₁`. -/
theorem splxE_P1_im (x : ℚ) : (splxE_P1 x).im = (splxE_P1im x : ℝ) := rfl

/-- `Re P₂`. -/
theorem splxE_P2_re (x : ℚ) : (splxE_P2 x).re = (splxE_P2re x : ℝ) := rfl

/-- `Im P₂`. -/
theorem splxE_P2_im (x : ℚ) : (splxE_P2 x).im = (splxE_P2im x : ℝ) := rfl

/-- `|√π − s_m| ≤ h_s`. -/
theorem splxE_sqrtPi_mid : |Real.sqrt Real.pi - (splnC_sm : ℝ)| ≤ (splxE_hs : ℝ) := by
  have h := splnC_sqrtPi
  rw [abs_le]
  simp only [splnC_sm, splxE_hs]
  push_cast
  constructor <;> linarith [h.1, h.2]

/-- `‖κ₊(x) − P₀‖ ≤ r₀` for rational `x ∈ [0, 4]`. -/
theorem splxE_encl0 (x : ℚ) (hx0 : (0 : ℝ) ≤ x) (hx4 : (x : ℝ) ≤ 4) :
    ‖splKernelPos x - splxE_P0 x‖ ≤ (splxE_r0 x : ℝ) := by
  have hT := splnTaylor (x : ℝ) hx0 hx4
  have hm := splnC_centre_mid x
  have hP : splnC_A x + (((splnC_sm : ℚ) : ℝ) : ℂ) * splnC_D x = splxE_P0 x := by
    apply Complex.ext
    · rw [splnC_AD_re]; rfl
    · rw [splnC_AD_im]; rfl
  rw [hP] at hm
  have hr : (splxE_r0 x : ℝ) = 2 * splnI 32 x + (((splnC_s1 : ℚ) : ℝ) - splnC_s0) * (x : ℝ) ^ 2 / 4 := by
    simp only [splxE_r0, splxE_hs]
    push_cast [splnC_Iq_cast]
    ring
  rw [hr]
  calc _ ≤ ‖splKernelPos x - splnCentre (Real.sqrt Real.pi) x‖ +
        ‖splnCentre (Real.sqrt Real.pi) x - splxE_P0 x‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ _ := add_le_add hT hm

/-- `‖κ₂(x) − P₂‖ ≤ r₂` for rational `x ∈ [0, 4]`, from X3. -/
theorem splxE_encl2 (hX : SplxSeriesFacts) (x : ℚ) (hx0 : (0 : ℝ) ≤ x) (hx4 : (x : ℝ) ≤ 4) :
    ‖splxK2 x - splxE_P2 x‖ ≤ (splxE_r2 x : ℝ) := by
  have hF := (hX x hx0 hx4).2
  have he : splxK2 x - splxE_P2 x =
      (((Real.sqrt Real.pi - (splnC_sm : ℝ) : ℝ)) : ℂ) * ((-1 + Complex.I) / 2) -
        Complex.I * (fresnelPrim x - splxFpoly x) := by
    rw [splxE_Fpoly_eq]
    apply Complex.ext <;>
      simp [splxK2, fresnelLimit, splxE_P2, splxE_P2re, splxE_P2im] <;> ring
  rw [he]
  have h1 : ‖(((Real.sqrt Real.pi - (splnC_sm : ℝ) : ℝ)) : ℂ) * ((-1 + Complex.I) / 2)‖ ≤ (splxE_hs : ℝ) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hn : ‖(-1 + Complex.I) / 2‖ ≤ 1 :=
      (Complex.norm_le_abs_re_add_abs_im _).trans (by norm_num)
    have hd := splxE_sqrtPi_mid
    calc _ ≤ (splxE_hs : ℝ) * 1 := mul_le_mul hd hn (norm_nonneg _) ((abs_nonneg _).trans hd)
      _ = _ := mul_one _
  have h2 : ‖Complex.I * (fresnelPrim x - splxFpoly x)‖ ≤
      2 * (x : ℝ) ^ 65 / (2 ^ 32 * (Nat.factorial 32 : ℝ) * 65) := by
    rw [norm_mul, Complex.norm_I, one_mul]
    exact hF
  have hr : (splxE_r2 x : ℝ) = 2 * (x : ℝ) ^ 65 / (2 ^ 32 * (Nat.factorial 32 : ℝ) * 65) + (splxE_hs : ℝ) := by
    simp only [splxE_r2, splxE_eF]
    push_cast
    ring
  rw [hr]
  exact (norm_sub_le _ _).trans (by linarith)

/-- `κ₁ = E + x κ₂`. -/
theorem splxE_K1_eq (x : ℝ) : splxK1 x = fresnelE x + (x : ℂ) * splxK2 x := by
  unfold splxK1 splxK2
  ring

/-- `P₁ = Epoly + x P₂`. -/
theorem splxE_P1_eq (x : ℚ) : splxE_P1 x = splxEpoly x + (((x : ℚ) : ℝ) : ℂ) * splxE_P2 x := by
  rw [splxE_Epoly_eq]
  apply Complex.ext <;> simp [splxE_P1, splxE_P2, splxE_P1re, splxE_P1im]

/-- `‖κ₁(x) − P₁‖ ≤ r₁` for rational `x ∈ [0, 4]`, from X3. -/
theorem splxE_encl1 (hX : SplxSeriesFacts) (x : ℚ) (hx0 : (0 : ℝ) ≤ x) (hx4 : (x : ℝ) ≤ 4) :
    ‖splxK1 x - splxE_P1 x‖ ≤ (splxE_r1 x : ℝ) := by
  have hE := (hX x hx0 hx4).1
  have h2 := splxE_encl2 hX x hx0 hx4
  have he : splxK1 x - splxE_P1 x =
      (fresnelE x - splxEpoly x) + (((x : ℚ) : ℝ) : ℂ) * (splxK2 x - splxE_P2 x) := by
    rw [splxE_K1_eq, splxE_P1_eq]
    ring
  have hr : (splxE_r1 x : ℝ) = 2 * ((x : ℝ) ^ 2 / 2) ^ 32 / (Nat.factorial 32 : ℝ) + (x : ℝ) * splxE_r2 x := by
    simp only [splxE_r1, splxE_eE]
    push_cast
    ring
  rw [he, hr]
  refine (norm_add_le _ _).trans (add_le_add hE ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hx0]
  exact mul_le_mul_of_nonneg_left h2 hx0

/-! ### The real inner product `Re(conj u · v)` -/

/-- `Re(conj u · v) = Re u Re v + Im u Im v`. -/
def splxE_ip (u v : ℂ) : ℝ := u.re * v.re + u.im * v.im

/-- `|Re(conj u · v)| ≤ ‖u‖ ‖v‖`. -/
theorem splxE_ip_le (u v : ℂ) : |splxE_ip u v| ≤ ‖u‖ * ‖v‖ := by
  have h : splxE_ip u v = ((starRingEnd ℂ) u * v).re := by
    simp [splxE_ip, Complex.mul_re]
  rw [h, ← Complex.norm_conj u, ← norm_mul]
  exact Complex.abs_re_le_norm _

/-- Perturbation of `Re(conj u · v)` around centres `p, q` with radii `r, s`. -/
theorem splxE_ip_sub (u v p q : ℂ) (r s : ℝ) (hu : ‖u - p‖ ≤ r) (hv : ‖v - q‖ ≤ s) :
    |splxE_ip u v - splxE_ip p q| ≤ r * (|q.re| + |q.im| + s) + (|p.re| + |p.im|) * s := by
  have e : splxE_ip u v - splxE_ip p q = splxE_ip (u - p) v + splxE_ip p (v - q) := by
    simp only [splxE_ip, Complex.sub_re, Complex.sub_im]
    ring
  rw [e]
  have h1 := splxE_ip_le (u - p) v
  have h2 := splxE_ip_le p (v - q)
  have hvn : ‖v‖ ≤ |q.re| + |q.im| + s := by
    have := norm_sub_norm_le v q
    linarith [Complex.norm_le_abs_re_add_abs_im q]
  have hpn := Complex.norm_le_abs_re_add_abs_im p
  have hr : 0 ≤ r := (norm_nonneg _).trans hu
  calc _ ≤ |splxE_ip (u - p) v| + |splxE_ip p (v - q)| := abs_add_le _ _
    _ ≤ ‖u - p‖ * ‖v‖ + ‖p‖ * ‖v - q‖ := add_le_add h1 h2
    _ ≤ _ := add_le_add (mul_le_mul hu hvn (norm_nonneg _) hr)
        (mul_le_mul hpn hv (norm_nonneg _) (by positivity))

/-! ### X4 -/

/-- `|G₁(x) − G₁c(x)| ≤ G₁e(x)` for rational `x ∈ [0, 4]`, from X3. -/
theorem splxE_G1_bound (hX : SplxSeriesFacts) (x : ℚ) (hx0 : (0 : ℝ) ≤ x) (hx4 : (x : ℝ) ≤ 4) :
    |splxG1 x - (splxE_G1c x : ℝ)| ≤ (splxE_G1e x : ℝ) := by
  have h := splxE_ip_sub _ _ _ _ _ _ (splxE_encl0 x hx0 hx4) (splxE_encl1 hX x hx0 hx4)
  simp only [splxE_P0_re, splxE_P0_im, splxE_P1_re, splxE_P1_im] at h
  have hG : splxG1 x = 2 * splxE_ip (splKernelPos x) (splxK1 x) := rfl
  have hc : (splxE_G1c x : ℝ) = 2 * splxE_ip (splxE_P0 x) (splxE_P1 x) := by
    simp only [splxE_G1c, splxE_ip, splxE_P0_re, splxE_P0_im, splxE_P1_re, splxE_P1_im]
    push_cast
    ring
  have he : (splxE_G1e x : ℝ) = 2 * ((splxE_r0 x : ℝ) * (|(splxE_P1re x : ℝ)| + |(splxE_P1im x : ℝ)| +
      (splxE_r1 x : ℝ)) + (|(splxE_P0re x : ℝ)| + |(splxE_P0im x : ℝ)|) * (splxE_r1 x : ℝ)) := by
    simp only [splxE_G1e]
    push_cast
    ring
  rw [hG, hc, he, ← mul_sub, abs_mul, abs_two]
  linarith

/-- **X4** From X3: `G₁(a) > 0` and `G₁(b) < 0`. -/
theorem splxSign : OscInt.Blueprint.SPLX.SplxSignFacts := by
  intro hX
  have h := splxE_signOK_true
  simp only [splxE_signOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨ha, hb⟩ := h
  have ha' : ((splxE_a : ℚ) : ℝ) = 446566817477 / 274877906944 := by norm_num [splxE_a]
  have hb' : ((splxE_b : ℚ) : ℝ) = 1116417043693 / 687194767360 := by norm_num [splxE_b]
  have hGa := splxE_G1_bound hX splxE_a (by rw [ha']; norm_num) (by rw [ha']; norm_num)
  have hGb := splxE_G1_bound hX splxE_b (by rw [hb']; norm_num) (by rw [hb']; norm_num)
  rw [ha'] at hGa
  rw [hb'] at hGb
  have ha2 : (0 : ℝ) < (splxE_G1c splxE_a : ℝ) - (splxE_G1e splxE_a : ℝ) := by exact_mod_cast ha
  have hb2 : (splxE_G1c splxE_b : ℝ) + (splxE_G1e splxE_b : ℝ) < 0 := by exact_mod_cast hb
  rw [abs_le] at hGa hGb
  constructor <;> linarith [hGa.1, hGa.2, hGb.1, hGb.2]


/-! ### X5 -/

/-- `κ₁′ = κ₂` on the line. -/
theorem splxE_hasDerivAt_K1 (u : ℝ) : HasDerivAt splxK1 (splxK2 u) u := by
  have h := (splKer_hasDerivAt_fresnelE u).add (((splKer_hasDerivAt_ofReal u).const_mul Complex.I).mul
    ((splValue_prim_hasDerivAt u).const_sub fresnelLimit))
  convert h using 1
  · rfl
  · unfold splxK2
    ring

/-- `‖F(y) − F(x)‖ ≤ |y − x|` (`F′ = E`, `‖E‖ = 1`). -/
theorem splxE_F_lip (x y : ℝ) : ‖fresnelPrim y - fresnelPrim x‖ ≤ 1 * ‖y - x‖ :=
  Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := Set.univ) (f' := fresnelE)
    (fun t _ => (splValue_prim_hasDerivAt t).hasDerivWithinAt) (fun t _ => (splKer_norm_fresnelE t).le)
    convex_univ trivial trivial

/-- `‖κ₂(t)‖ ≤ 2/t ≤ 5/4` for `t ≥ 8/5`. -/
theorem splxE_K2_le (t : ℝ) (ht : 8 / 5 ≤ t) : ‖splxK2 t‖ ≤ 5 / 4 := by
  have h := splnT_fresnelFacts.2.2 t (by linarith)
  unfold splxK2
  rw [norm_mul, Complex.norm_I, one_mul, norm_sub_rev]
  refine h.trans ?_
  rw [div_le_iff₀ (by linarith)]
  linarith

/-- `‖κ₁(y) − κ₁(x)‖ ≤ (5/4)|y − x|` on `[8/5, 33/20]`. -/
theorem splxE_K1_lip (x y : ℝ) (hx : x ∈ Set.Icc (8 / 5 : ℝ) (33 / 20)) (hy : y ∈ Set.Icc (8 / 5 : ℝ) (33 / 20)) :
    ‖splxK1 y - splxK1 x‖ ≤ 5 / 4 * ‖y - x‖ :=
  Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f' := splxK2)
    (fun t _ => (splxE_hasDerivAt_K1 t).hasDerivWithinAt) (fun t ht => splxE_K2_le t ht.1) (convex_Icc _ _) hx hy

/-- `‖κ₊(y) − κ₊(x)‖ ≤ K|y − x|` on `[8/5, 33/20]` when `‖κ₁‖ ≤ K` there. -/
theorem splxE_Kp_lip (K : ℝ) (hK : ∀ t ∈ Set.Icc (8 / 5 : ℝ) (33 / 20), ‖splxK1 t‖ ≤ K) (x y : ℝ)
    (hx : x ∈ Set.Icc (8 / 5 : ℝ) (33 / 20)) (hy : y ∈ Set.Icc (8 / 5 : ℝ) (33 / 20)) :
    ‖splKernelPos y - splKernelPos x‖ ≤ K * ‖y - x‖ :=
  Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f' := splxK1)
    (fun t _ => (splKer_hasDerivAt_kernelPos splnT_fresnelFacts t).hasDerivWithinAt) hK (convex_Icc _ _) hx hy

/-- **X5** From X3: `G₂ < 0` on `[8/5, 33/20]`. -/
theorem splxCurv : OscInt.Blueprint.SPLX.SplxCurvFacts := by
  intro hX x hx1 hx2
  have hm' : ((splxE_m : ℚ) : ℝ) = 13 / 8 := by norm_num [splxE_m]
  have hm0 : (0 : ℝ) ≤ (splxE_m : ℝ) := by rw [hm']; norm_num
  have hm4 : (splxE_m : ℝ) ≤ 4 := by rw [hm']; norm_num
  have hmS : ((splxE_m : ℚ) : ℝ) ∈ Set.Icc (8 / 5 : ℝ) (33 / 20) := by rw [hm']; norm_num
  have hxS : x ∈ Set.Icc (8 / 5 : ℝ) (33 / 20) := ⟨hx1, hx2⟩
  have hdist : ∀ t ∈ Set.Icc (8 / 5 : ℝ) (33 / 20), ‖t - (splxE_m : ℝ)‖ ≤ 1 / 40 := by
    intro t ht
    rw [Real.norm_eq_abs, abs_le, hm']
    constructor <;> linarith [ht.1, ht.2]
  have hdx := hdist x hxS
  -- the enclosures at `m`
  have e0 := splxE_encl0 splxE_m hm0 hm4
  have e1 := splxE_encl1 hX splxE_m hm0 hm4
  have e2 := splxE_encl2 hX splxE_m hm0 hm4
  -- `‖κ₂(x) − κ₂(m)‖ ≤ h`
  have d2 : ‖splxK2 x - splxK2 (splxE_m : ℝ)‖ ≤ 1 / 40 := by
    have h := splxE_F_lip (splxE_m : ℝ) x
    have he : splxK2 x - splxK2 (splxE_m : ℝ) = -Complex.I * (fresnelPrim x - fresnelPrim (splxE_m : ℝ)) := by
      unfold splxK2
      ring
    rw [he, norm_mul, norm_neg, Complex.norm_I, one_mul]
    linarith
  -- `‖κ₁‖ ≤ K₁` on the cell
  have hK1e : (splxE_K1 : ℝ) = |(splxE_P1 splxE_m).re| + |(splxE_P1 splxE_m).im| + (splxE_r1 splxE_m : ℝ) +
      5 / 4 * (1 / 40) := by
    simp only [splxE_K1, splxE_P1_re, splxE_P1_im]
    push_cast
    ring
  have hK1 : ∀ t ∈ Set.Icc (8 / 5 : ℝ) (33 / 20), ‖splxK1 t‖ ≤ (splxE_K1 : ℝ) := by
    intro t ht
    have h1 := splxE_K1_lip (splxE_m : ℝ) t hmS ht
    have hdt := hdist t ht
    have hP1 := Complex.norm_le_abs_re_add_abs_im (splxE_P1 splxE_m)
    have n1 := norm_sub_norm_le (splxK1 t) (splxK1 (splxE_m : ℝ))
    have n2 := norm_sub_norm_le (splxK1 (splxE_m : ℝ)) (splxE_P1 splxE_m)
    rw [hK1e]
    linarith
  -- `‖κ₊(x) − κ₊(m)‖ ≤ K₁ h`
  have dp : ‖splKernelPos x - splKernelPos (splxE_m : ℝ)‖ ≤ (splxE_K1 : ℝ) * (1 / 40) := by
    have h := splxE_Kp_lip _ hK1 (splxE_m : ℝ) x hmS hxS
    have hK0 : 0 ≤ (splxE_K1 : ℝ) := (norm_nonneg _).trans (hK1 x hxS)
    exact h.trans (mul_le_mul_of_nonneg_left hdx hK0)
  have hk1x := hK1 x hxS
  have hk2x := splxE_K2_le x hx1
  -- `‖κ₊(m)‖ ≤ |P₀(m)|₁ + r₀(m)`
  have hk0e : (splxE_k0m : ℝ) = |(splxE_P0 splxE_m).re| + |(splxE_P0 splxE_m).im| + (splxE_r0 splxE_m : ℝ) := by
    simp only [splxE_k0m, splxE_P0_re, splxE_P0_im]
    push_cast
    ring
  have hk0m : ‖splKernelPos (splxE_m : ℝ)‖ ≤ (splxE_k0m : ℝ) := by
    have hP0 := Complex.norm_le_abs_re_add_abs_im (splxE_P0 splxE_m)
    have n0 := norm_sub_norm_le (splKernelPos (splxE_m : ℝ)) (splxE_P0 splxE_m)
    rw [hk0e]
    linarith
  -- the split of `Re(conj κ₊ κ₂)(x)`
  have hsplit : splxE_ip (splKernelPos x) (splxK2 x) =
      splxE_ip (splKernelPos (splxE_m : ℝ)) (splxK2 (splxE_m : ℝ)) +
        splxE_ip (splKernelPos x - splKernelPos (splxE_m : ℝ)) (splxK2 x) +
          splxE_ip (splKernelPos (splxE_m : ℝ)) (splxK2 x - splxK2 (splxE_m : ℝ)) := by
    simp only [splxE_ip, Complex.sub_re, Complex.sub_im]
    ring
  have i0 := splxE_ip_sub _ _ _ _ _ _ e0 e2
  have i1 := splxE_ip_le (splKernelPos x - splKernelPos (splxE_m : ℝ)) (splxK2 x)
  have i2 := splxE_ip_le (splKernelPos (splxE_m : ℝ)) (splxK2 x - splxK2 (splxE_m : ℝ))
  have hreM : (splxE_reM : ℝ) = splxE_ip (splxE_P0 splxE_m) (splxE_P2 splxE_m) +
      ((splxE_r0 splxE_m : ℝ) * (|(splxE_P2 splxE_m).re| + |(splxE_P2 splxE_m).im| + (splxE_r2 splxE_m : ℝ)) +
        (|(splxE_P0 splxE_m).re| + |(splxE_P0 splxE_m).im|) * (splxE_r2 splxE_m : ℝ)) := by
    simp only [splxE_reM, splxE_ip, splxE_P0_re, splxE_P0_im, splxE_P2_re, splxE_P2_im]
    push_cast
    ring
  have hG2e : (splxE_G2up : ℝ) = 2 * ((splxE_K1 : ℝ) ^ 2 + (splxE_reM : ℝ) +
      (splxE_K1 : ℝ) * (1 / 40) * (5 / 4) + (splxE_k0m : ℝ) * (1 / 40)) := by
    simp only [splxE_G2up]
    push_cast
    ring
  have hneg : (splxE_G2up : ℝ) < 0 := by exact_mod_cast of_decide_eq_true splxE_G2up_neg
  -- the products
  have p1 : ‖splKernelPos x - splKernelPos (splxE_m : ℝ)‖ * ‖splxK2 x‖ ≤ (splxE_K1 : ℝ) * (1 / 40) * (5 / 4) :=
    mul_le_mul dp hk2x (norm_nonneg _) ((norm_nonneg _).trans dp)
  have p2 : ‖splKernelPos (splxE_m : ℝ)‖ * ‖splxK2 x - splxK2 (splxE_m : ℝ)‖ ≤ (splxE_k0m : ℝ) * (1 / 40) :=
    mul_le_mul hk0m d2 (norm_nonneg _) ((norm_nonneg _).trans hk0m)
  have sq : ‖splxK1 x‖ ^ 2 ≤ (splxE_K1 : ℝ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hk1x 2
  have hG : splxG2 x = 2 * (‖splxK1 x‖ ^ 2 + splxE_ip (splKernelPos x) (splxK2 x)) := rfl
  rw [abs_le] at i0 i1 i2
  rw [hG, hsplit]
  linarith [i0.2, i1.2, i2.2]

end OscInt.SPLXAux
