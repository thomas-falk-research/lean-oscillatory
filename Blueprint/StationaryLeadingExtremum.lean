/-
Copyright (c) 2026 Thomas Falk III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Falk III
SPDX-License-Identifier: Apache-2.0
-/
import OscInt.Statements.StationaryLeadingExtremum
import Blueprint.StationaryLeading
import Blueprint.StationaryLeadingSharp

/-!
# Blueprint of batch SPLX (SPLX-M, SPLX-V, SPLX-K, SPLX-B)

Route: `docs/proof-SPLX.md`. One `…Facts` proposition per part; the lead's assembly
(`OscInt/Front/StationaryLeadingExtremumAssembly.lean`) derives the four statements from them and from the proved
batches SPL and SPL-N. `κ₊ = splKernelPos`, `E = fresnelE`, `F = fresnelPrim`, `L = fresnelLimit`;
`κ₁ = E + ix(L − F)` and `κ₂ = i(L − F)` are the witnesses of SPL-N part N4 (`splnSecond`), whose proposition is
existential; the parts prove the derivatives directly (route, notation paragraph). Constants:
`a = 446566817477/2³⁸`, `b = 1116417043693/(5·2³⁷)`, `c = 4465668174771/(5·2³⁹)` (the midpoint of `[a, b]`),
`A = 8/5`, `B = 33/20`, `q = 72197399/10⁸`, `L₋ = 72197399899801/10¹⁴`, `U = 36098699949901/(5·10¹³)`.
-/

namespace OscInt.Blueprint.SPLX

open OscInt.Statements OscInt.Blueprint.StationaryLeading

/-- `κ₁(x) = E(x) + ix(L − F(x))`, the derivative of `κ₊` (a witness of SPL-N's `splnSecond`; the derivative is
proved in the parts). -/
noncomputable def splxK1 (x : ℝ) : ℂ := fresnelE x + Complex.I * (x : ℂ) * (fresnelLimit - fresnelPrim x)

/-- `κ₂(x) = i(L − F(x))`, the derivative of `κ₁` (a witness of SPL-N's `splnSecond`; the derivative is proved in
the parts). -/
noncomputable def splxK2 (x : ℝ) : ℂ := Complex.I * (fresnelLimit - fresnelPrim x)

/-- `G = ‖κ₊‖²`. -/
noncomputable def splxG (x : ℝ) : ℝ := ‖splKernelPos x‖ ^ 2

/-- `G₁ = 2 Re(conj κ₊ · κ₁)`, the derivative of `G`. -/
noncomputable def splxG1 (x : ℝ) : ℝ :=
  2 * ((splKernelPos x).re * (splxK1 x).re + (splKernelPos x).im * (splxK1 x).im)

/-- `G₂ = 2(‖κ₁‖² + Re(conj κ₊ · κ₂))`, the derivative of `G₁`. -/
noncomputable def splxG2 (x : ℝ) : ℝ :=
  2 * (‖splxK1 x‖ ^ 2 + ((splKernelPos x).re * (splxK2 x).re + (splKernelPos x).im * (splxK2 x).im))

/-- The 32-term Taylor polynomial of `E(x) = exp(i x²/2)`. -/
noncomputable def splxEpoly (x : ℝ) : ℂ :=
  ∑ n ∈ Finset.range 32, (((x ^ 2 / 2 : ℝ) : ℂ) * Complex.I) ^ n / (n.factorial : ℂ)

/-- The 32-term Taylor polynomial of `F(x) = ∫₀ˣ E`: `Σ_{n<32} iⁿ x^{2n+1}/(2ⁿ n! (2n + 1))`. -/
noncomputable def splxFpoly (x : ℝ) : ℂ :=
  ∑ n ∈ Finset.range 32,
    Complex.I ^ n * ((x ^ (2 * n + 1) / (2 ^ n * (n.factorial : ℝ) * (2 * n + 1)) : ℝ) : ℂ)

/-- **X1** (the 17 exclusion cells): `‖κ₊‖ ≤ q` on `[1/2, A]` and on `[B, 4]`. -/
def SplxCellsFacts : Prop :=
  (∀ x : ℝ, 1 / 2 ≤ x → x ≤ 8 / 5 → ‖splKernelPos x‖ ≤ 72197399 / 100000000) ∧
    ∀ x : ℝ, 33 / 20 ≤ x → x ≤ 4 → ‖splKernelPos x‖ ≤ 72197399 / 100000000

/-- **X2** (the value cell and the lower point): `‖κ₊‖ ≤ U` on `[a, b]`, and `L₋ < ‖κ₊(c)‖`. -/
def SplxValueFacts : Prop :=
  (∀ x : ℝ, 446566817477 / 274877906944 ≤ x → x ≤ 1116417043693 / 687194767360 →
      ‖splKernelPos x‖ ≤ 36098699949901 / 50000000000000) ∧
    (72197399899801 / 100000000000000 : ℝ) < ‖splKernelPos (4465668174771 / 2748779069440)‖

/-- **X3** (series enclosures): for `0 ≤ x ≤ 4`, `‖E(x) − Epoly(x)‖ ≤ 2 (x²/2)³²/32!` and
`‖F(x) − Fpoly(x)‖ ≤ 2 x⁶⁵/(2³² 32! 65)`. -/
def SplxSeriesFacts : Prop :=
  ∀ x : ℝ, 0 ≤ x → x ≤ 4 →
    ‖fresnelE x - splxEpoly x‖ ≤ 2 * (x ^ 2 / 2) ^ 32 / (Nat.factorial 32 : ℝ) ∧
      ‖fresnelPrim x - splxFpoly x‖ ≤ 2 * x ^ 65 / (2 ^ 32 * (Nat.factorial 32 : ℝ) * 65)

/-- **X4** (the signs of `G₁` at the bracket's ends): from X3, `G₁(a) > 0` and `G₁(b) < 0`. -/
def SplxSignFacts : Prop :=
  SplxSeriesFacts →
    0 < splxG1 (446566817477 / 274877906944) ∧ splxG1 (1116417043693 / 687194767360) < 0

/-- **X5** (curvature): from X3, `G₂ < 0` on `[A, B]`. -/
def SplxCurvFacts : Prop :=
  SplxSeriesFacts → ∀ x : ℝ, 8 / 5 ≤ x → x ≤ 33 / 20 → splxG2 x < 0

/-- **X6** (calculus): if `G₁(a) > 0 > G₁(b)` and `G₂ < 0` on `[A, B]`, then there is `x* ∈ (a, b)` with
`G(x) < G(x*)` for every `x ∈ [A, B]` other than `x*`. -/
def SplxCalcFacts : Prop :=
  0 < splxG1 (446566817477 / 274877906944) → splxG1 (1116417043693 / 687194767360) < 0 →
    (∀ x : ℝ, 8 / 5 ≤ x → x ≤ 33 / 20 → splxG2 x < 0) →
      ∃ xs : ℝ, (446566817477 / 274877906944 : ℝ) < xs ∧ xs < 1116417043693 / 687194767360 ∧
        ∀ x : ℝ, 8 / 5 ≤ x → x ≤ 33 / 20 → x ≠ xs → splxG x < splxG xs

end OscInt.Blueprint.SPLX
