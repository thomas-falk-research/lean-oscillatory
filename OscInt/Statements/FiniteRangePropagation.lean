/-
Copyright (c) 2026 Thomas Falk III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Falk III
SPDX-License-Identifier: Apache-2.0
-/
import OscInt.Statements.FiniteRange

/-!
# Batch PRP: finite-time propagation bounds for the finite-range lattice group (statements only)

Mathematics: `docs/statements.md`, "Batch PRP". Written, stamped and blind-reviewed before any Lean proof of these
statements exists (`CONTRIBUTING.md`; `docs/lessons.md`, rule 1). The route on paper is the session-18 research
packet, work package PROPAGATION (items PROP-P, PROP-S, PROP-U and the exact recurrence of P2), recorded in
`review/2026-11-29-session18-packet-answers.md`. Every statement reuses the frozen definitions of batch FRG
(`OscInt/Statements/FiniteRange.lean`: `hopApply`, `hopMass`, `IsHermitianHopping`, `IsFiniteRangeSolution`), whose
four statements are machine-checked as stated.

Notation: `H` is the coordinate formula `(H g)(x) = Σ_{z ∈ S} h(z) g(x − z)`; the Taylor polynomial of order `N` of
`u(t) = e^{itH} f` at the site `x` is `p_N(x) = Σ_{k ≤ N} (it)^k/k! (H^k f)(x)`, and its remainder radius is
`r_N = (|t| M)^{N+1}/(N+1)!`, `M = Σ_{z ∈ S} |h(z)|` (FRG-T).
* PROP-P `FiniteRangeEnclosureStatement`: for Hermitian `h`, every solution, real `t`, `N` and site `x`, the real and
  imaginary parts of `u(t, x)` lie within `r_N ‖f‖` of those of `p_N(x)`, the modulus lies in
  `[|p_N(x)| − r_N ‖f‖, min(‖f‖, |p_N(x)| + r_N ‖f‖)]`, and the squared modulus in the squares of those ends (the lower
  end taken nonnegative).
* PROP-S `FiniteRangeSupportStatement`: for the unit datum `δ_y`, `p_N` vanishes outside the set `R_N(y)` of sites
  reachable from `y` in at most `N` hops of `S`, and a bound `m` for `|p_N|` on `R_N(y)` gives
  `|u(t, x)| ≤ min(1, m + r_N)` at every site of `ℤ^d`.
* PROP-U `FiniteRangePerturbationStatement`: for two Hermitian hoppings `h`, `g` on one offset set and solutions `u`,
  `v` of the same datum, `‖u(t) − v(s)‖` is at most `2‖f‖`, `(|t − s| M_h + |s| M_{h−g}) ‖f‖` and
  `(|t − s| M_g + |t| M_{h−g}) ‖f‖`, for all real `t`, `s` (no commutation assumed).
* PROP-R `FiniteRangeRecurrenceStatement`: the exact integer recurrence of the packet's P2. For Gaussian-integer
  numerators `c` and a positive common denominator `D` (`h(z) = c(z)/D` on `S`) and a rational time `t = a/b`, `b > 0`,
  `W_0 = δ_y`, `W_k(x) = Σ_{z ∈ S} c(z) W_{k−1}(x − z)`, `A_0 = δ_y`, `A_k = (b D k) A_{k−1} + (i a)^k W_k`, one has
  `p_N(x) = A_N(x)/((b D)^N N!)` exactly. No Hermitian hypothesis; `S = ∅`, `a = 0` and `a < 0` are included.
* HOP-E `HopEntryStatement`: the composite statement of the certificate kind `hop-entry`. Under the hypotheses of
  PROP-R and Hermitian `h`, the datum `δ_y` has exactly one solution `u`, and with `P = A_N(x)/((b D)^N N!)` and the
  rational mass `M' = Σ_{z ∈ S} (|Re c(z)| + |Im c(z)|)/D ≥ M`, `r = (|a/b| M')^{N+1}/(N+1)!`: the real and imaginary
  parts of `u(a/b, x)` lie within `r` of those of `P`, its modulus in `[|P| − r, min(1, |P| + r)]`, and its squared
  modulus in the squares of those ends.

Modelling choices: the infinite lattice `ℤ^d` only (no finite device, open or periodic box: work package HOP-2 and
PROP-B, not stated here); scalar hopping only (no matrix-valued hopping, no band or phase classification); `d = 0`
and `S = ∅` are included; the physical Schrödinger equation `i ψ′ = H_phys ψ` is the case `H = −H_phys`. The
recurrence is a mathematical definition of the algorithm's values, not a statement about any program.
-/

namespace OscInt.Statements

/-- The unit datum at the site `y`, as a coordinate function: `δ_y(x) = 1` if `x = y`, else `0`. -/
def siteDelta (d : ℕ) (y : Fin d → ℤ) (x : Fin d → ℤ) : ℂ :=
  if x = y then 1 else 0

/-- The Taylor polynomial `p_N(x) = Σ_{k ≤ N} (it)^k/k! (H^k g)(x)` of FRG-T, for a coordinate function `g`. -/
noncomputable def hopTaylor (d : ℕ) (S : Finset (Fin d → ℤ)) (h : (Fin d → ℤ) → ℂ) (g : (Fin d → ℤ) → ℂ) (t : ℝ)
    (N : ℕ) (x : Fin d → ℤ) : ℂ :=
  ∑ k ∈ Finset.range (N + 1), (Complex.I * t) ^ k / (k.factorial : ℂ) * (hopApply d S h)^[k] g x

/-- The remainder radius `r_N = (|t| M)^{N+1}/(N+1)!` of FRG-T, for the mass `M`. -/
noncomputable def hopRadius (M t : ℝ) (N : ℕ) : ℝ :=
  (|t| * M) ^ (N + 1) / ((N + 1).factorial : ℝ)

/-- The sites reachable from `y` in at most `N` hops of `S`: `R_0 = {y}`, `R_{N+1} = R_N ∪ (R_N + S)`. -/
def hopReach (d : ℕ) (S : Finset (Fin d → ℤ)) (y : Fin d → ℤ) : ℕ → Finset (Fin d → ℤ)
  | 0 => {y}
  | N + 1 => hopReach d S y N ∪ Finset.image₂ (· + ·) (hopReach d S y N) S

/-- The walk numerators `W_0 = δ_y`, `W_k(x) = Σ_{z ∈ S} c(z) W_{k−1}(x − z)`, in the Gaussian integers. -/
def gaussWalk (d : ℕ) (S : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → GaussianInt) (y : Fin d → ℤ) :
    ℕ → (Fin d → ℤ) → GaussianInt
  | 0 => fun x => if x = y then 1 else 0
  | k + 1 => fun x => ∑ z ∈ S, c z * gaussWalk d S c y k (x - z)

/-- The Taylor numerators `A_0 = δ_y`, `A_k = (b D k) A_{k−1} + (i a)^k W_k`, in the Gaussian integers. -/
def gaussTaylorNum (d : ℕ) (S : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → GaussianInt) (D : ℕ) (a : ℤ) (b : ℕ)
    (y : Fin d → ℤ) : ℕ → (Fin d → ℤ) → GaussianInt
  | 0 => fun x => if x = y then 1 else 0
  | k + 1 => fun x =>
      ((b * D * (k + 1) : ℕ) : GaussianInt) * gaussTaylorNum d S c D a b y k x +
        (⟨0, a⟩ : GaussianInt) ^ (k + 1) * gaussWalk d S c y (k + 1) x

/-- The rational mass `M' = Σ_{z ∈ S} (|Re c(z)| + |Im c(z)|)/D`, an upper bound for `Σ_{z ∈ S} |c(z)/D|`. -/
noncomputable def gaussMass (d : ℕ) (S : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → GaussianInt) (D : ℕ) : ℝ :=
  (∑ z ∈ S, ((|(c z).re| + |(c z).im| : ℤ) : ℝ)) / (D : ℝ)

/-- **PROP-P** Rectangle, modulus and squared-modulus enclosures of `u(t, x)` from the Taylor polynomial of FRG-T,
for a Hermitian hopping. -/
def FiniteRangeEnclosureStatement : Prop :=
  ∀ (d : ℕ) (S : Finset (Fin d → ℤ)) (h : (Fin d → ℤ) → ℂ), IsHermitianHopping d S h →
    ∀ (f : LatticeL2 d) (u : ℝ → LatticeL2 d), IsFiniteRangeSolution d S h f u →
      ∀ (t : ℝ) (N : ℕ) (x : Fin d → ℤ),
        |(u t x).re - (hopTaylor d S h (fun y => f y) t N x).re| ≤ hopRadius (hopMass d S h) t N * ‖f‖ ∧
        |(u t x).im - (hopTaylor d S h (fun y => f y) t N x).im| ≤ hopRadius (hopMass d S h) t N * ‖f‖ ∧
        ‖hopTaylor d S h (fun y => f y) t N x‖ - hopRadius (hopMass d S h) t N * ‖f‖ ≤ ‖u t x‖ ∧
        ‖u t x‖ ≤ min ‖f‖ (‖hopTaylor d S h (fun y => f y) t N x‖ + hopRadius (hopMass d S h) t N * ‖f‖) ∧
        (max 0 (‖hopTaylor d S h (fun y => f y) t N x‖ - hopRadius (hopMass d S h) t N * ‖f‖)) ^ 2 ≤
          ‖u t x‖ ^ 2 ∧
        ‖u t x‖ ^ 2 ≤
          (min ‖f‖ (‖hopTaylor d S h (fun y => f y) t N x‖ + hopRadius (hopMass d S h) t N * ‖f‖)) ^ 2

theorem statement_pin_FiniteRangeEnclosure :
    FiniteRangeEnclosureStatement = FiniteRangeEnclosureStatement := rfl

/-- **PROP-S** For the unit datum at `y`: the Taylor polynomial vanishes outside the reachable set `R_N(y)`, and a
bound `m` for its modulus on `R_N(y)` bounds `|u(t, x)|` by `min(1, m + r_N)` at every site. -/
def FiniteRangeSupportStatement : Prop :=
  ∀ (d : ℕ) (S : Finset (Fin d → ℤ)) (h : (Fin d → ℤ) → ℂ), IsHermitianHopping d S h →
    ∀ (y : Fin d → ℤ) (u : ℝ → LatticeL2 d), IsFiniteRangeSolution d S h (lp.single 2 y 1) u →
      ∀ (t : ℝ) (N : ℕ),
        (∀ x, x ∉ hopReach d S y N → hopTaylor d S h (siteDelta d y) t N x = 0) ∧
        ∀ m : ℝ, (∀ x ∈ hopReach d S y N, ‖hopTaylor d S h (siteDelta d y) t N x‖ ≤ m) →
          ∀ x, ‖u t x‖ ≤ min 1 (m + hopRadius (hopMass d S h) t N)

theorem statement_pin_FiniteRangeSupport : FiniteRangeSupportStatement = FiniteRangeSupportStatement := rfl

/-- **PROP-U** Two Hermitian hoppings `h`, `g` on one offset set, solutions `u`, `v` of one datum `f`: for all real
`t`, `s`, `‖u(t) − v(s)‖ ≤ 2‖f‖`, `≤ (|t − s| M_h + |s| M_{h−g}) ‖f‖` and `≤ (|t − s| M_g + |t| M_{h−g}) ‖f‖`. -/
def FiniteRangePerturbationStatement : Prop :=
  ∀ (d : ℕ) (S : Finset (Fin d → ℤ)) (h g : (Fin d → ℤ) → ℂ), IsHermitianHopping d S h →
    IsHermitianHopping d S g →
    ∀ (f : LatticeL2 d) (u v : ℝ → LatticeL2 d), IsFiniteRangeSolution d S h f u →
      IsFiniteRangeSolution d S g f v → ∀ t s : ℝ,
        ‖u t - v s‖ ≤ 2 * ‖f‖ ∧
        ‖u t - v s‖ ≤ (|t - s| * hopMass d S h + |s| * hopMass d S (h - g)) * ‖f‖ ∧
        ‖u t - v s‖ ≤ (|t - s| * hopMass d S g + |t| * hopMass d S (h - g)) * ‖f‖

theorem statement_pin_FiniteRangePerturbation :
    FiniteRangePerturbationStatement = FiniteRangePerturbationStatement := rfl

/-- **PROP-R** The exact Gaussian-integer recurrence computes the Taylor polynomial: if `h(z) = c(z)/D` on `S`,
`D > 0`, and `t = a/b`, `b > 0`, then `p_N(x) = A_N(x)/((b D)^N N!)` for the unit datum at `y`, every `N` and `x`. -/
def FiniteRangeRecurrenceStatement : Prop :=
  ∀ (d : ℕ) (S : Finset (Fin d → ℤ)) (h : (Fin d → ℤ) → ℂ) (c : (Fin d → ℤ) → GaussianInt) (D : ℕ), 0 < D →
    (∀ z ∈ S, h z = GaussianInt.toComplex (c z) / (D : ℂ)) →
    ∀ (a : ℤ) (b : ℕ), 0 < b → ∀ (y : Fin d → ℤ) (N : ℕ) (x : Fin d → ℤ),
      hopTaylor d S h (siteDelta d y) ((a : ℝ) / (b : ℝ)) N x =
        GaussianInt.toComplex (gaussTaylorNum d S c D a b y N x) /
          (((b * D : ℕ) : ℂ) ^ N * (N.factorial : ℂ))

theorem statement_pin_FiniteRangeRecurrence :
    FiniteRangeRecurrenceStatement = FiniteRangeRecurrenceStatement := rfl

/-- **HOP-E** The composite statement of the certificate kind `hop-entry`: under the hypotheses of PROP-R and for a
Hermitian hopping, the unit datum at `y` has exactly one solution, and every solution satisfies at `t = a/b` and the
site `x` the four enclosures with centre `P = A_N(x)/((b D)^N N!)` and radius `r = (|a/b| M')^{N+1}/(N+1)!`,
`M' = Σ_{z ∈ S} (|Re c(z)| + |Im c(z)|)/D`. -/
def HopEntryStatement : Prop :=
  ∀ (d : ℕ) (S : Finset (Fin d → ℤ)) (h : (Fin d → ℤ) → ℂ) (c : (Fin d → ℤ) → GaussianInt) (D : ℕ), 0 < D →
    (∀ z ∈ S, h z = GaussianInt.toComplex (c z) / (D : ℂ)) → IsHermitianHopping d S h →
    ∀ (a : ℤ) (b : ℕ), 0 < b → ∀ (y : Fin d → ℤ) (N : ℕ) (x : Fin d → ℤ),
      (∃! u : ℝ → LatticeL2 d, IsFiniteRangeSolution d S h (lp.single 2 y 1) u) ∧
      ∀ u : ℝ → LatticeL2 d, IsFiniteRangeSolution d S h (lp.single 2 y 1) u →
        let P : ℂ := GaussianInt.toComplex (gaussTaylorNum d S c D a b y N x) /
          (((b * D : ℕ) : ℂ) ^ N * (N.factorial : ℂ))
        let r : ℝ := hopRadius (gaussMass d S c D) ((a : ℝ) / (b : ℝ)) N
        let w : ℂ := u ((a : ℝ) / (b : ℝ)) x
        |w.re - P.re| ≤ r ∧ |w.im - P.im| ≤ r ∧ ‖P‖ - r ≤ ‖w‖ ∧ ‖w‖ ≤ min 1 (‖P‖ + r) ∧
          (max 0 (‖P‖ - r)) ^ 2 ≤ ‖w‖ ^ 2 ∧ ‖w‖ ^ 2 ≤ (min 1 (‖P‖ + r)) ^ 2

theorem statement_pin_HopEntry : HopEntryStatement = HopEntryStatement := rfl

end OscInt.Statements
