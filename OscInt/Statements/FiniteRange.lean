/-
Copyright (c) 2026 Thomas Falk III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Falk III
SPDX-License-Identifier: Apache-2.0
-/
import OscInt.Statements.LatticeGroup

/-!
# Batch FRG: the scalar finite-range lattice group on ℤ^d (statements only)

Mathematics: `docs/statements.md`, "Batch FRG". Written, stamped and blind-reviewed before any Lean proof of these
statements exists (`CONTRIBUTING.md`; `docs/lessons.md`, rule 1). The route on paper is older: the session-18
research packet (work packages HOP-2 and PROPAGATION), recorded in `review/2026-11-29-session18-packet-answers.md`.

The equation `u′(t) = i H u(t)` on `ℓ²(ℤ^d)` for a finite-range hopping operator
`(H g)(x) = Σ_{z ∈ S} h(z) g(x − z)`, `S` a finite set of offsets and `h : ℤ^d → ℂ` (only its values on `S` enter),
stated through its solutions as in batch LS: a curve `u : ℝ → ℓ²(ℤ^d)` that is differentiable in the `ℓ²` norm at
every real time, with derivative `i H u(t)` site by site. Batch LS is the case `S = {0, ±e_j}`, `h(±e_j) = 1`,
`h(0) = −2d` (`H = Δ`). Hermitian means `S = −S` and `h(−z) = conj h(z)` on `S`; `M = Σ_{z ∈ S} |h(z)|`.
* FRG-E `FiniteRangeExistsUniqueStatement`: every `ℓ²` datum has exactly one solution (no Hermitian hypothesis).
* FRG-N `FiniteRangeNormStatement`: for Hermitian `h`, every solution keeps its norm: `‖u(t)‖ = ‖u(0)‖`, all real `t`.
* FRG-T `FiniteRangeTaylorStatement`: for Hermitian `h`, every solution, every real `t`, `N ∈ ℕ` and site `x`:
  `|u(t, x) − Σ_{k ≤ N} (it)^k/k! (H^k f)(x)| ≤ (|t| M)^{N+1}/(N+1)! · ‖f‖`, `H^k` the `k`-fold application of the
  coordinate formula to `f = u(0)` (a finite sum).
* FRG-K `FiniteRangeKernelStatement`: for Hermitian `h`, every solution is the convolution of its datum with
  `G(t, n) = (2π)^{−d} ∫_{[−π, π]^d} e^{i(t P(k) + n·k)} dk`, `P(k) = Σ_{z ∈ S} h(z) e^{−i z·k}` (absolutely
  convergent).

Modelling choices: `ℓ²(ℤ^d)` and the solution notion are those of batch LS (`LatticeL2`, coordinates of `lp`); no
operator is constructed in this file; `d = 0` and `S = ∅` are included. The physical Schrödinger equation
`i ψ′ = H_phys ψ` is the case `H = −H_phys`. Matrix-valued hopping, finite devices and periodic boxes are not stated.
-/

namespace OscInt.Statements

/-- The hopping `h` is Hermitian on the offset set `S`: `S = −S` and `h(−z) = conj h(z)` for `z ∈ S`. -/
def IsHermitianHopping (d : ℕ) (S : Finset (Fin d → ℤ)) (h : (Fin d → ℤ) → ℂ) : Prop :=
  ∀ z ∈ S, -z ∈ S ∧ h (-z) = (starRingEnd ℂ) (h z)

/-- The finite-range hopping operator on coordinates: `(H g)(x) = Σ_{z ∈ S} h(z) g(x − z)`. -/
def hopApply (d : ℕ) (S : Finset (Fin d → ℤ)) (h : (Fin d → ℤ) → ℂ) (g : (Fin d → ℤ) → ℂ) (x : Fin d → ℤ) : ℂ :=
  ∑ z ∈ S, h z * g (x - z)

/-- The hopping mass `M = Σ_{z ∈ S} |h(z)|`. -/
noncomputable def hopMass (d : ℕ) (S : Finset (Fin d → ℤ)) (h : (Fin d → ℤ) → ℂ) : ℝ :=
  ∑ z ∈ S, ‖h z‖

/-- `u` solves `u′ = i H u` in `ℓ²(ℤ^d)` with `u(0) = f`: at every real time `u` is differentiable in the `ℓ²` norm,
and its derivative is `i (H u(t))` at every site. -/
def IsFiniteRangeSolution (d : ℕ) (S : Finset (Fin d → ℤ)) (h : (Fin d → ℤ) → ℂ) (f : LatticeL2 d)
    (u : ℝ → LatticeL2 d) : Prop :=
  u 0 = f ∧ ∀ t : ℝ, ∃ w : LatticeL2 d, HasDerivAt u w t ∧
    ∀ x : Fin d → ℤ, w x = Complex.I * hopApply d S h (fun y => u t y) x

/-- The symbol `P(k) = Σ_{z ∈ S} h(z) e^{−i z·k}` of the hopping operator. -/
noncomputable def hopSymbol (d : ℕ) (S : Finset (Fin d → ℤ)) (h : (Fin d → ℤ) → ℂ) (k : Fin d → ℝ) : ℂ :=
  ∑ z ∈ S, h z * Complex.exp (-(↑(∑ j, (z j : ℝ) * k j) * Complex.I))

/-- The finite-range kernel `G(t, n) = (2π)^{−d} ∫_{[−π, π]^d} e^{i(t P(k) + n·k)} dk`. -/
noncomputable def hopKernel (d : ℕ) (S : Finset (Fin d → ℤ)) (h : (Fin d → ℤ) → ℂ) (t : ℝ) (n : Fin d → ℤ) : ℂ :=
  (((2 * Real.pi) ^ d : ℝ)⁻¹ : ℂ) *
    ∫ k in hypercubeBox d, Complex.exp ((↑t * hopSymbol d S h k + ↑(∑ j, (n j : ℝ) * k j)) * Complex.I)

/-- **FRG-E** Every datum `f ∈ ℓ²(ℤ^d)` has exactly one solution of `u′ = i H u` with `u(0) = f`, for every finite
offset set `S` and every hopping `h` (no Hermitian hypothesis). -/
def FiniteRangeExistsUniqueStatement : Prop :=
  ∀ (d : ℕ) (S : Finset (Fin d → ℤ)) (h : (Fin d → ℤ) → ℂ) (f : LatticeL2 d),
    ∃! u : ℝ → LatticeL2 d, IsFiniteRangeSolution d S h f u

theorem statement_pin_FiniteRangeExistsUnique :
    FiniteRangeExistsUniqueStatement = FiniteRangeExistsUniqueStatement := rfl

/-- **FRG-N** For a Hermitian hopping, every solution keeps its `ℓ²` norm: `‖u(t)‖ = ‖f‖` for every real `t`. -/
def FiniteRangeNormStatement : Prop :=
  ∀ (d : ℕ) (S : Finset (Fin d → ℤ)) (h : (Fin d → ℤ) → ℂ), IsHermitianHopping d S h →
    ∀ (f : LatticeL2 d) (u : ℝ → LatticeL2 d), IsFiniteRangeSolution d S h f u →
      ∀ t : ℝ, ‖u t‖ = ‖f‖

theorem statement_pin_FiniteRangeNorm : FiniteRangeNormStatement = FiniteRangeNormStatement := rfl

/-- **FRG-T** Taylor bound at every site, for a Hermitian hopping: for every solution, real `t`, `N ∈ ℕ` and site
`x`, `|u(t, x) − Σ_{k ≤ N} (it)^k/k! (H^k f)(x)| ≤ (|t| M)^{N+1}/(N+1)! · ‖f‖`, `M = Σ_{z ∈ S} |h(z)|`. -/
def FiniteRangeTaylorStatement : Prop :=
  ∀ (d : ℕ) (S : Finset (Fin d → ℤ)) (h : (Fin d → ℤ) → ℂ), IsHermitianHopping d S h →
    ∀ (f : LatticeL2 d) (u : ℝ → LatticeL2 d), IsFiniteRangeSolution d S h f u →
      ∀ (t : ℝ) (N : ℕ) (x : Fin d → ℤ),
        ‖u t x - ∑ k ∈ Finset.range (N + 1),
            (Complex.I * t) ^ k / (k.factorial : ℂ) * (hopApply d S h)^[k] (fun y => f y) x‖ ≤
          (|t| * hopMass d S h) ^ (N + 1) / ((N + 1).factorial : ℝ) * ‖f‖

theorem statement_pin_FiniteRangeTaylor : FiniteRangeTaylorStatement = FiniteRangeTaylorStatement := rfl

/-- **FRG-K** For a Hermitian hopping, every solution is the kernel convolution of its datum: for every real `t` and
site `x`, the series `Σ_y G(t, x − y) f(y)` converges absolutely and equals `u(t, x)`. -/
def FiniteRangeKernelStatement : Prop :=
  ∀ (d : ℕ) (S : Finset (Fin d → ℤ)) (h : (Fin d → ℤ) → ℂ), IsHermitianHopping d S h →
    ∀ (f : LatticeL2 d) (u : ℝ → LatticeL2 d), IsFiniteRangeSolution d S h f u →
      ∀ (t : ℝ) (x : Fin d → ℤ),
        Summable (fun y : Fin d → ℤ => ‖hopKernel d S h t (x - y) * f y‖) ∧
          u t x = ∑' y : Fin d → ℤ, hopKernel d S h t (x - y) * f y

theorem statement_pin_FiniteRangeKernel : FiniteRangeKernelStatement = FiniteRangeKernelStatement := rfl

end OscInt.Statements
