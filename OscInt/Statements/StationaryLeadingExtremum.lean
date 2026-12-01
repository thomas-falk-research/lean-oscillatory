/-
Copyright (c) 2026 Thomas Falk III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Falk III
SPDX-License-Identifier: Apache-2.0
-/
import OscInt.Statements.StationaryLeading

/-!
# Batch SPLX: where the kernel of the quadratic-phase remainder is largest, and the best constant to 10⁻¹⁴

Mathematics: `docs/statements.md`, "Batch SPLX". Written, stamped and blind-reviewed before any Lean proof of these
statements exists (`CONTRIBUTING.md`; `docs/lessons.md`, rule 1). A proof route on paper and an exact rational
certificate are older: the external research packet of 2026-11-30, recorded in
`review/2026-11-30-session20-packet-answers.md`.

Symbols as in batch SPL (`OscInt/Statements/StationaryLeading.lean`): the odd kernel `κ = splKernel`, the remainder
`R(g, λ) = splRemainder g λ`, the amplitude class `SplAmplitude`. The bracket is `a = 446566817477/2³⁸` and
`b = 1116417043693/(5·2³⁷)`, of width `b − a = 1/1374389534720 < 10⁻¹²`; the value bounds are
`L = 72197399899801/10¹⁴` and `U = 36098699949901/(5·10¹³)`, with `U − L = 10⁻¹⁴`.

* SPLX-M `SplKernelArgmaxStatement`: some `x* ∈ (a, b)` has `|κ(x)| ≤ |κ(x*)|` for every real `x`, with equality
  exactly at `x = x*` and `x = −x*`.
* SPLX-V `SplKernelMaxValueStatement`: some `x* ∈ (a, b)` at which `|κ|` is largest has `L < |κ(x*)| ≤ U`.
* SPLX-K `StationaryLeadingTightStatement`: `|R(g, λ)| ≤ U ‖g₃‖₁ λ^{−3/2}` (SPL-K with `7/8` replaced by `U`).
* SPLX-B `StationaryLeadingBestConstantStatement`: some `x* ∈ (a, b)` at which `|κ|` is largest has `|κ(x*)|` as the
  least constant `c` with `|R(g, λ)| ≤ c ‖g₃‖₁ λ^{−3/2}` for every amplitude and every `λ > 0`.

Nothing is said about other critical points of `|κ|`, about an amplitude attaining the constant, or about other
amplitude classes. Modelling choices as in batch SPL.
-/

namespace OscInt.Statements
open MeasureTheory

/-- **SPLX-M** `|κ|` has exactly two maximisers on the real line, `x*` and `−x*`, with `x*` in
`(446566817477/2³⁸, 1116417043693/(5·2³⁷))`, an interval of width `1/1374389534720 < 10⁻¹²`. -/
def SplKernelArgmaxStatement : Prop :=
  ∃ xs : ℝ, (446566817477 / 274877906944 : ℝ) < xs ∧ xs < 1116417043693 / 687194767360 ∧
    ∀ x : ℝ, ‖splKernel x‖ ≤ ‖splKernel xs‖ ∧ (‖splKernel x‖ = ‖splKernel xs‖ ↔ x = xs ∨ x = -xs)

theorem statement_pin_SplKernelArgmax : SplKernelArgmaxStatement = SplKernelArgmaxStatement := rfl

/-- **SPLX-V** The largest value of `|κ|` is attained at some `x*` in `(446566817477/2³⁸, 1116417043693/(5·2³⁷))` and
lies in `(72197399899801/10¹⁴, 36098699949901/(5·10¹³)]`, an interval of width `10⁻¹⁴`. -/
def SplKernelMaxValueStatement : Prop :=
  ∃ xs : ℝ, (446566817477 / 274877906944 : ℝ) < xs ∧ xs < 1116417043693 / 687194767360 ∧
    (∀ x : ℝ, ‖splKernel x‖ ≤ ‖splKernel xs‖) ∧
    (72197399899801 / 100000000000000 : ℝ) < ‖splKernel xs‖ ∧
    ‖splKernel xs‖ ≤ 36098699949901 / 50000000000000

theorem statement_pin_SplKernelMaxValue : SplKernelMaxValueStatement = SplKernelMaxValueStatement := rfl

/-- **SPLX-K** The leading term of the quadratic-phase integral with remainder at most
`(36098699949901/(5·10¹³)) ‖g‴‖₁ λ^{−3/2}`. -/
def StationaryLeadingTightStatement : Prop :=
  ∀ (g g₁ g₂ g₃ : ℝ → ℂ) (lam : ℝ), SplAmplitude g g₁ g₂ g₃ → 0 < lam →
    ‖splRemainder g lam‖ ≤ (36098699949901 / 50000000000000 : ℝ) * (∫ t, ‖g₃ t‖) * lam ^ (-(3 : ℝ) / 2)

theorem statement_pin_StationaryLeadingTight : StationaryLeadingTightStatement = StationaryLeadingTightStatement :=
  rfl

/-- **SPLX-B** The best constant of SPL-K is `|κ(x*)|` for a maximiser `x*` of `|κ|` in
`(446566817477/2³⁸, 1116417043693/(5·2³⁷))`: it is the least `c` such that `|R(g, λ)| ≤ c ‖g‴‖₁ λ^{−3/2}` for every
amplitude and every `λ > 0`. -/
def StationaryLeadingBestConstantStatement : Prop :=
  ∃ xs : ℝ, (446566817477 / 274877906944 : ℝ) < xs ∧ xs < 1116417043693 / 687194767360 ∧
    (∀ x : ℝ, ‖splKernel x‖ ≤ ‖splKernel xs‖) ∧
    IsLeast {c : ℝ | ∀ (g g₁ g₂ g₃ : ℝ → ℂ) (lam : ℝ), SplAmplitude g g₁ g₂ g₃ → 0 < lam →
      ‖splRemainder g lam‖ ≤ c * (∫ t, ‖g₃ t‖) * lam ^ (-(3 : ℝ) / 2)} ‖splKernel xs‖

theorem statement_pin_StationaryLeadingBestConstant :
    StationaryLeadingBestConstantStatement = StationaryLeadingBestConstantStatement := rfl

end OscInt.Statements
