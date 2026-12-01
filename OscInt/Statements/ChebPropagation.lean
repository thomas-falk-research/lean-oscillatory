/-
Copyright (c) 2026 Thomas Falk III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Falk III
SPDX-License-Identifier: Apache-2.0
-/
import OscInt.Statements.FiniteRangePropagation
import Mathlib.RingTheory.Polynomial.Chebyshev

/-!
# Batch CHEB: Chebyshev propagation for the finite-range lattice group (statements only)

Mathematics: `docs/statements.md`, "Batch CHEB". Written, stamped and blind-reviewed before any Lean proof of these
statements exists (`CONTRIBUTING.md`; `docs/lessons.md`, rule 1). A route on paper and exact prototypes are older:
the external research packet of 2026-11-30 (work package WP-CHEB), recorded in
`review/2026-11-30-session20-packet-answers.md` (section 6). Every statement reuses the frozen definitions of batches
FRG and PRP (`hopApply`, `IsHermitianHopping`, `IsFiniteRangeSolution`, `siteDelta`, `hopReach`), whose statements
are machine-checked as stated.

Notation. `T_n` is the Chebyshev polynomial of the first kind (`Polynomial.Chebyshev.T ℝ n`). For a hopping `h` on a
finite offset set `S`: the onsite value `c₀ = Re h(0)` if `0 ∈ S` (it is real when `h` is Hermitian), else `0`; the
scale `R = Σ_{z ∈ S, z ≠ 0} (|Re h(z)| + |Im h(z)|)`; the normalised off-diagonal operator
`(𝒮 g)(x) = R⁻¹ Σ_{z ∈ S, z ≠ 0} h(z) g(x − z)` (with Lean's `R⁻¹ = 0` when `R = 0`); `T_n(𝒮)` by the three-term
recurrence on coordinate functions. For a real `a` and `M ∈ ℕ` the coefficients
`c_n(a, M) = Σ_{n ≤ j ≤ M, j − n even} (i a)^j / j! · w_n · C(j, (j − n)/2) / 2^j`, `w_0 = 1`, `w_n = 2` for `n > 0`,
and the radius `e_{N,M}(a) = |a|^{M+1}/(M+1)! + Σ_{N < n ≤ M} (|Re c_n| + |Im c_n|)`.
* CHEB-C `ChebCoeffStatement`: `Σ_{j ≤ M} (i a x)^j / j! = Σ_{n ≤ M} c_n(a, M) T_n(x)` for all real `a`, `x`, and
  `c_n` is real for even `n`, purely imaginary for odd `n`.
* CHEB-P `ChebScalarStatement`: `|e^{i a x} − Σ_{n ≤ N} c_n(a, M) T_n(x)| ≤ e_{N,M}(a)` for real `a`, `|x| ≤ 1`, all
  `N`, `M`.
* CHEB-N `ChebContractionStatement`: for Hermitian `h`, `T_n(𝒮)` maps every `ℓ²` datum to an `ℓ²` function of no
  larger norm.
* CHEB-E `ChebPropagationStatement`: for Hermitian `h` and every solution `u` of `u′ = i H u`, `u(0) = f`:
  `‖u(t) − e^{i t c₀} Σ_{n ≤ N} c_n(t R, M) T_n(𝒮) f‖ ≤ e_{N,M}(t R) ‖f‖` in `ℓ²`, all real `t`, all `N`, `M`.
* CHEB-R `ChebHalfDepthStatement`: for Hermitian `h` and sites `x`, `y`:
  `(T_{2m}(𝒮) δ_y)(x) = 2 Σ_s conj((T_m(𝒮) δ_x)(s)) (T_m(𝒮) δ_y)(s) − δ_y(x)` and
  `(T_{2m+1}(𝒮) δ_y)(x) = 2 Σ_s conj((T_m(𝒮) δ_x)(s)) (T_{m+1}(𝒮) δ_y)(s) − (𝒮 δ_y)(x)`, the sums over the sites
  reachable from `x` in at most `m` off-diagonal hops.
* CHEB-X `ChebRecurrenceStatement`: if `h(z) = c(z)/D` on `S` with Gaussian-integer `c`, `D > 0`, and the integer
  scale `R' = Σ_{z ∈ S, z ≠ 0} (|Re c(z)| + |Im c(z)|)` is positive, then `(T_n(𝒮) δ_y)(x) = B_n(x)/R'^n` exactly, for
  the Gaussian-integer recurrence `B_0 = δ_y`, `B_1 = C B_0`, `B_{n+2} = 2 C B_{n+1} − R'² B_n`,
  `(C g)(x) = Σ_{z ∈ S, z ≠ 0} c(z) g(x − z)`. No Hermitian hypothesis.
* CHEB-M `HopChebModulusStatement`: the composite statement of the proposed certificate kind `hop-cheb-modulus`. Under
  the hypotheses of CHEB-X without `R' > 0`, Hermitian `h`, `t = a/b` with `b > 0`: the datum `δ_y` has exactly one
  solution, and with `α = t R'/D`, `P = Σ_{n ≤ N} c_n(α, M) B_n(x)/R'^n` and `e = e_{N,M}(α)` every solution has
  `|P| − e ≤ |u(t, x)| ≤ min(1, |P| + e)` and the squares of those ends (the lower end taken nonnegative).

Modelling choices: the infinite lattice `ℤ^d` (no finite device or periodic box); scalar hopping; `d = 0`, `S = ∅`,
`R = 0` and `N > M` are included (for `R = 0` the radius is `0` and the centre is `δ_y(x)`). The gauge factor
`e^{i t c₀}` is kept in CHEB-E; CHEB-M states only the modulus, which does not depend on it, and no statement here
states real or imaginary parts of `u(t, x)` from the gauge-removed centre. The recurrences are mathematical
definitions of an algorithm's values, not statements about any program.
-/

namespace OscInt.Statements

/-- The Chebyshev coefficient `c_n(a, M) = Σ_{n ≤ j ≤ M, j − n even} (i a)^j / j! · w_n · C(j, (j − n)/2) / 2^j`,
`w_0 = 1`, `w_n = 2` for `n > 0`. -/
noncomputable def chebCoeff (a : ℝ) (M n : ℕ) : ℂ :=
  ∑ j ∈ Finset.Icc n M,
    if Even (j - n) then
      (Complex.I * (a : ℂ)) ^ j / (j.factorial : ℂ) * ((if n = 0 then 1 else 2 : ℕ) : ℂ) *
        ((j.choose ((j - n) / 2) : ℕ) : ℂ) / (2 : ℂ) ^ j
    else 0

/-- The radius `e_{N,M}(a) = |a|^{M+1}/(M+1)! + Σ_{N < n ≤ M} (|Re c_n(a, M)| + |Im c_n(a, M)|)`. -/
noncomputable def chebRadius (a : ℝ) (N M : ℕ) : ℝ :=
  |a| ^ (M + 1) / ((M + 1).factorial : ℝ) +
    ∑ n ∈ Finset.Ioc N M, (|(chebCoeff a M n).re| + |(chebCoeff a M n).im|)

/-- The onsite value `c₀ = Re h(0)` if `0 ∈ S`, else `0`. -/
noncomputable def hopOnsite (d : ℕ) (S : Finset (Fin d → ℤ)) (h : (Fin d → ℤ) → ℂ) : ℝ :=
  if (0 : Fin d → ℤ) ∈ S then (h 0).re else 0

/-- The scale `R = Σ_{z ∈ S, z ≠ 0} (|Re h(z)| + |Im h(z)|)`. -/
noncomputable def chebScale (d : ℕ) (S : Finset (Fin d → ℤ)) (h : (Fin d → ℤ) → ℂ) : ℝ :=
  ∑ z ∈ S.filter (· ≠ 0), (|(h z).re| + |(h z).im|)

/-- The normalised off-diagonal operator on coordinates: `(𝒮 g)(x) = R⁻¹ Σ_{z ∈ S, z ≠ 0} h(z) g(x − z)`. -/
noncomputable def chebStep (d : ℕ) (S : Finset (Fin d → ℤ)) (h : (Fin d → ℤ) → ℂ) (g : (Fin d → ℤ) → ℂ)
    (x : Fin d → ℤ) : ℂ :=
  hopApply d (S.filter (· ≠ 0)) h g x / (chebScale d S h : ℂ)

/-- `T_n(𝒮) g` on coordinates: `T_0(𝒮) g = g`, `T_1(𝒮) g = 𝒮 g`, `T_{n+2}(𝒮) g = 2 𝒮 T_{n+1}(𝒮) g − T_n(𝒮) g`. -/
noncomputable def chebApply (d : ℕ) (S : Finset (Fin d → ℤ)) (h : (Fin d → ℤ) → ℂ) :
    ℕ → ((Fin d → ℤ) → ℂ) → (Fin d → ℤ) → ℂ
  | 0 => fun g => g
  | 1 => fun g => chebStep d S h g
  | n + 2 => fun g x => 2 * chebStep d S h (chebApply d S h (n + 1) g) x - chebApply d S h n g x

/-- `Q_N(𝒮) g = Σ_{n ≤ N} c_n(t R, M) T_n(𝒮) g` on coordinates. -/
noncomputable def chebPoly (d : ℕ) (S : Finset (Fin d → ℤ)) (h : (Fin d → ℤ) → ℂ) (t : ℝ) (N M : ℕ)
    (g : (Fin d → ℤ) → ℂ) (x : Fin d → ℤ) : ℂ :=
  ∑ n ∈ Finset.range (N + 1), chebCoeff (t * chebScale d S h) M n * chebApply d S h n g x

/-- The integer scale `R' = Σ_{z ∈ S, z ≠ 0} (|Re c(z)| + |Im c(z)|)`. -/
def gaussChebScale (d : ℕ) (S : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → GaussianInt) : ℤ :=
  ∑ z ∈ S.filter (· ≠ 0), (|(c z).re| + |(c z).im|)

/-- The Chebyshev numerators `B_0 = δ_y`, `B_1 = C B_0`, `B_{n+2} = 2 C B_{n+1} − R'² B_n`,
`(C g)(x) = Σ_{z ∈ S, z ≠ 0} c(z) g(x − z)`, in the Gaussian integers. -/
def gaussCheb (d : ℕ) (S : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → GaussianInt) (y : Fin d → ℤ) :
    ℕ → (Fin d → ℤ) → GaussianInt
  | 0 => fun x => if x = y then 1 else 0
  | 1 => fun x => ∑ z ∈ S.filter (· ≠ 0), c z * gaussCheb d S c y 0 (x - z)
  | n + 2 => fun x =>
      2 * ∑ z ∈ S.filter (· ≠ 0), c z * gaussCheb d S c y (n + 1) (x - z) -
        ((gaussChebScale d S c : GaussianInt)) ^ 2 * gaussCheb d S c y n x

/-- **CHEB-C** The truncated exponential series is a Chebyshev sum with the coefficients `c_n(a, M)`, and `c_n` is
real for even `n` and purely imaginary for odd `n`. -/
def ChebCoeffStatement : Prop :=
  ∀ (a x : ℝ) (M : ℕ),
    (∑ j ∈ Finset.range (M + 1), (Complex.I * ((a * x : ℝ) : ℂ)) ^ j / (j.factorial : ℂ)) =
        ∑ n ∈ Finset.range (M + 1), chebCoeff a M n * (((Polynomial.Chebyshev.T ℝ n).eval x : ℝ) : ℂ) ∧
      ∀ n : ℕ, (Even n → (chebCoeff a M n).im = 0) ∧ (Odd n → (chebCoeff a M n).re = 0)

theorem statement_pin_ChebCoeff : ChebCoeffStatement = ChebCoeffStatement := rfl

/-- **CHEB-P** Scalar Chebyshev approximation of `e^{i a x}` on `[−1, 1]` with the radius `e_{N,M}(a)`. -/
def ChebScalarStatement : Prop :=
  ∀ (a x : ℝ), |x| ≤ 1 → ∀ N M : ℕ,
    ‖Complex.exp (Complex.I * ((a * x : ℝ) : ℂ)) -
        ∑ n ∈ Finset.range (N + 1), chebCoeff a M n * (((Polynomial.Chebyshev.T ℝ n).eval x : ℝ) : ℂ)‖ ≤
      chebRadius a N M

theorem statement_pin_ChebScalar : ChebScalarStatement = ChebScalarStatement := rfl

/-- **CHEB-N** For a Hermitian hopping, `T_n(𝒮)` maps every `ℓ²` datum to an `ℓ²` function of no larger norm. -/
def ChebContractionStatement : Prop :=
  ∀ (d : ℕ) (S : Finset (Fin d → ℤ)) (h : (Fin d → ℤ) → ℂ), IsHermitianHopping d S h →
    ∀ (f : LatticeL2 d) (n : ℕ), ∃ w : LatticeL2 d,
      (∀ x, w x = chebApply d S h n (fun y => f y) x) ∧ ‖w‖ ≤ ‖f‖

theorem statement_pin_ChebContraction : ChebContractionStatement = ChebContractionStatement := rfl

/-- **CHEB-E** For a Hermitian hopping, every solution is within `e_{N,M}(t R) ‖f‖` in `ℓ²` of the gauge-restored
Chebyshev sum `e^{i t c₀} Σ_{n ≤ N} c_n(t R, M) T_n(𝒮) f`, for all real `t` and all `N`, `M`. -/
def ChebPropagationStatement : Prop :=
  ∀ (d : ℕ) (S : Finset (Fin d → ℤ)) (h : (Fin d → ℤ) → ℂ), IsHermitianHopping d S h →
    ∀ (f : LatticeL2 d) (u : ℝ → LatticeL2 d), IsFiniteRangeSolution d S h f u →
      ∀ (t : ℝ) (N M : ℕ), ∃ w : LatticeL2 d,
        (∀ x, w x = Complex.exp (Complex.I * ((t * hopOnsite d S h : ℝ) : ℂ)) *
          chebPoly d S h t N M (fun y => f y) x) ∧
        ‖u t - w‖ ≤ chebRadius (t * chebScale d S h) N M * ‖f‖

theorem statement_pin_ChebPropagation : ChebPropagationStatement = ChebPropagationStatement := rfl

/-- **CHEB-R** Half-depth identities for unit data, for a Hermitian hopping: `T_{2m}` and `T_{2m+1}` at the pair of
sites `(x, y)` from `T_m` at `x` and `T_m`, `T_{m+1}` at `y`, summed over the sites reachable from `x` in at most `m`
off-diagonal hops. -/
def ChebHalfDepthStatement : Prop :=
  ∀ (d : ℕ) (S : Finset (Fin d → ℤ)) (h : (Fin d → ℤ) → ℂ), IsHermitianHopping d S h →
    ∀ (x y : Fin d → ℤ) (m : ℕ),
      chebApply d S h (2 * m) (siteDelta d y) x =
          2 * ∑ s ∈ hopReach d (S.filter (· ≠ 0)) x m,
              (starRingEnd ℂ) (chebApply d S h m (siteDelta d x) s) * chebApply d S h m (siteDelta d y) s -
            siteDelta d y x ∧
        chebApply d S h (2 * m + 1) (siteDelta d y) x =
          2 * ∑ s ∈ hopReach d (S.filter (· ≠ 0)) x m,
              (starRingEnd ℂ) (chebApply d S h m (siteDelta d x) s) * chebApply d S h (m + 1) (siteDelta d y) s -
            chebStep d S h (siteDelta d y) x

theorem statement_pin_ChebHalfDepth : ChebHalfDepthStatement = ChebHalfDepthStatement := rfl

/-- **CHEB-X** The exact Gaussian-integer Chebyshev recurrence: if `h(z) = c(z)/D` on `S`, `D > 0`, and the integer
scale `R'` is positive, then `(T_n(𝒮) δ_y)(x) = B_n(x)/R'^n` for every `n` and `x`. -/
def ChebRecurrenceStatement : Prop :=
  ∀ (d : ℕ) (S : Finset (Fin d → ℤ)) (h : (Fin d → ℤ) → ℂ) (c : (Fin d → ℤ) → GaussianInt) (D : ℕ), 0 < D →
    (∀ z ∈ S, h z = GaussianInt.toComplex (c z) / (D : ℂ)) → 0 < gaussChebScale d S c →
    ∀ (y : Fin d → ℤ) (n : ℕ) (x : Fin d → ℤ),
      chebApply d S h n (siteDelta d y) x =
        GaussianInt.toComplex (gaussCheb d S c y n x) / ((gaussChebScale d S c : ℂ) ^ n)

theorem statement_pin_ChebRecurrence : ChebRecurrenceStatement = ChebRecurrenceStatement := rfl

/-- **CHEB-M** The composite statement of the proposed certificate kind `hop-cheb-modulus`: under the hypotheses of
CHEB-X without `R' > 0` and for a Hermitian hopping, the unit datum at `y` has exactly one solution, and every
solution satisfies at `t = a/b` and the site `x` the modulus and squared-modulus enclosures with centre
`P = Σ_{n ≤ N} c_n(α, M) B_n(x)/R'^n`, `α = (a/b) R'/D`, and radius `e = e_{N,M}(α)`. -/
def HopChebModulusStatement : Prop :=
  ∀ (d : ℕ) (S : Finset (Fin d → ℤ)) (h : (Fin d → ℤ) → ℂ) (c : (Fin d → ℤ) → GaussianInt) (D : ℕ), 0 < D →
    (∀ z ∈ S, h z = GaussianInt.toComplex (c z) / (D : ℂ)) → IsHermitianHopping d S h →
    ∀ (a : ℤ) (b : ℕ), 0 < b → ∀ (y : Fin d → ℤ) (N M : ℕ) (x : Fin d → ℤ),
      (∃! u : ℝ → LatticeL2 d, IsFiniteRangeSolution d S h (lp.single 2 y 1) u) ∧
      ∀ u : ℝ → LatticeL2 d, IsFiniteRangeSolution d S h (lp.single 2 y 1) u →
        let α : ℝ := (a : ℝ) / (b : ℝ) * ((gaussChebScale d S c : ℝ) / (D : ℝ))
        let P : ℂ := ∑ n ∈ Finset.range (N + 1),
          chebCoeff α M n * (GaussianInt.toComplex (gaussCheb d S c y n x) / ((gaussChebScale d S c : ℂ) ^ n))
        let e : ℝ := chebRadius α N M
        let w : ℂ := u ((a : ℝ) / (b : ℝ)) x
        ‖P‖ - e ≤ ‖w‖ ∧ ‖w‖ ≤ min 1 (‖P‖ + e) ∧
          (max 0 (‖P‖ - e)) ^ 2 ≤ ‖w‖ ^ 2 ∧ ‖w‖ ^ 2 ≤ (min 1 (‖P‖ + e)) ^ 2

theorem statement_pin_HopChebModulus : HopChebModulusStatement = HopChebModulusStatement := rfl

end OscInt.Statements
