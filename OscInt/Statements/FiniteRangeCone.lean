/-
Copyright (c) 2026 Thomas Falk III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Falk III
SPDX-License-Identifier: Apache-2.0
-/
import OscInt.Statements.FiniteRangePropagation

/-!
# Batch CONE: weighted propagation envelopes for the finite-range lattice group (statements only)

Mathematics: `docs/statements.md`, "Batch CONE". Written, stamped and blind-reviewed before any Lean proof of these
statements exists (`CONTRIBUTING.md`; `docs/lessons.md`, rule 1). A route on paper and exact prototypes are older:
the external research packet of 2026-11-30 (work package WP-CONE), recorded in
`review/2026-11-30-session20-packet-answers.md` (section 7). Every statement reuses the frozen definitions of batches
FRG and PRP (`hopApply`, `IsHermitianHopping`, `IsFiniteRangeSolution`, `GaussianInt.toComplex`), whose statements are
machine-checked as stated.

Notation: for `q : Fin d → ℝ` with every `q_j > 0`, the weight `w_q(z) = ∏_j q_j^{z_j}` (integer powers) and the rate
`B_q = (1/2) Σ_{z ∈ S} |h(z)| · |w_q(z) − w_q(z)⁻¹|`; `u` is a solution of `u′ = i H u` with `u(0) = δ_y`.
* CONE-W `ConeWeightedStatement`: for Hermitian `h` and real `t`, `Σ_x w_q(x − y)² |u(t, x)|²` converges and is at
  most `exp(2|t| B_q)`.
* CONE-T `ConeTailStatement`: for `Q > 0`, `Σ_{x : w_q(x − y) ≥ Q} |u(t, x)|² ≤ min(1, exp(2|t| B_q)/Q²)`.
* CONE-A `ConeAmplitudeStatement`: `|u(t, x)| ≤ min(1, exp(|t| B_q)/w_q(x − y))` at every site.
* CONE-X `ConeExpStatement`: for real `x ≥ 0`, `n`, `j` with `x/2^j < n + 2`, `exp x ≤ E_{n,j}(x)`, where
  `E_{n,j}(x) = (Σ_{k ≤ n} x₀^k/k! + x₀^{n+1}/((n+1)! (1 − x₀/(n+2))))^{2^j}`, `x₀ = x/2^j`.
* CONE-E `HopTailStatement`: the composite statement of the proposed certificate kind `hop-tail` (no checker
  implements it): for `h = c/D` on `S` with Gaussian-integer `c`, `D > 0`, Hermitian, the rational rate
  `B′_q = (1/2) Σ_{z ∈ S} (|Re c(z)| + |Im c(z)|)/D · |w_q(z) − w_q(z)⁻¹| ≥ B_q`, and `2|t| B′_q/2^j < n + 2`: the unit
  datum has exactly one solution, and every solution satisfies CONE-T and CONE-A with `exp(2|t| B_q)` and
  `exp(|t| B_q)` replaced by `E_{n,j}(2|t| B′_q)` and `E_{n,j}(|t| B′_q)`.

Modelling choices: the infinite lattice `ℤ^d` only (no finite device, open or periodic box: the weight does not
descend to a quotient); unit data at sites only; scalar hopping; real weights and times (a checker's rational inputs are
a special case); `d = 0` and `S = ∅` are included. The bounds say nothing about the sharp velocity of propagation.
-/

namespace OscInt.Statements

/-- The weight `w_q(z) = ∏_j q_j^{z_j}` (integer powers). -/
noncomputable def coneWeight (d : ℕ) (q : Fin d → ℝ) (z : Fin d → ℤ) : ℝ :=
  ∏ j, q j ^ z j

/-- The rate `B_q = (1/2) Σ_{z ∈ S} |h(z)| · |w_q(z) − w_q(z)⁻¹|`. -/
noncomputable def coneRate (d : ℕ) (S : Finset (Fin d → ℤ)) (h : (Fin d → ℤ) → ℂ) (q : Fin d → ℝ) : ℝ :=
  (∑ z ∈ S, ‖h z‖ * |coneWeight d q z - (coneWeight d q z)⁻¹|) / 2

/-- The rational rate `B′_q = (1/2) Σ_{z ∈ S} (|Re c(z)| + |Im c(z)|)/D · |w_q(z) − w_q(z)⁻¹|`. -/
noncomputable def coneGaussRate (d : ℕ) (S : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → GaussianInt) (D : ℕ)
    (q : Fin d → ℝ) : ℝ :=
  (∑ z ∈ S, ((|(c z).re| + |(c z).im| : ℤ) : ℝ) / (D : ℝ) * |coneWeight d q z - (coneWeight d q z)⁻¹|) / 2

/-- The exponential majorant `E_{n,j}(x) = (Σ_{k ≤ n} x₀^k/k! + x₀^{n+1}/((n+1)! (1 − x₀/(n+2))))^{2^j}`,
`x₀ = x/2^j`. -/
noncomputable def coneExpMajorant (x : ℝ) (n j : ℕ) : ℝ :=
  (∑ k ∈ Finset.range (n + 1), (x / 2 ^ j) ^ k / (k.factorial : ℝ) +
      (x / 2 ^ j) ^ (n + 1) / (((n + 1).factorial : ℝ) * (1 - x / 2 ^ j / ((n : ℝ) + 2)))) ^ (2 ^ j)

/-- **CONE-W** For a Hermitian hopping, positive weights `q` and every solution `u` with `u(0) = δ_y`: at every real
`t`, `Σ_x w_q(x − y)² |u(t, x)|²` converges and is at most `exp(2|t| B_q)`. -/
def ConeWeightedStatement : Prop :=
  ∀ (d : ℕ) (S : Finset (Fin d → ℤ)) (h : (Fin d → ℤ) → ℂ), IsHermitianHopping d S h →
    ∀ (q : Fin d → ℝ), (∀ j, 0 < q j) →
    ∀ (y : Fin d → ℤ) (u : ℝ → LatticeL2 d), IsFiniteRangeSolution d S h (lp.single 2 y 1) u →
      ∀ t : ℝ,
        Summable (fun x : Fin d → ℤ => coneWeight d q (x - y) ^ 2 * ‖u t x‖ ^ 2) ∧
          ∑' x : Fin d → ℤ, coneWeight d q (x - y) ^ 2 * ‖u t x‖ ^ 2 ≤
            Real.exp (2 * |t| * coneRate d S h q)

theorem statement_pin_ConeWeighted : ConeWeightedStatement = ConeWeightedStatement := rfl

/-- **CONE-T** The tail beyond the weight level `Q > 0`: `Σ_{x : w_q(x − y) ≥ Q} |u(t, x)|²` converges and is at most
`min(1, exp(2|t| B_q)/Q²)`. -/
def ConeTailStatement : Prop :=
  ∀ (d : ℕ) (S : Finset (Fin d → ℤ)) (h : (Fin d → ℤ) → ℂ), IsHermitianHopping d S h →
    ∀ (q : Fin d → ℝ), (∀ j, 0 < q j) →
    ∀ (y : Fin d → ℤ) (u : ℝ → LatticeL2 d), IsFiniteRangeSolution d S h (lp.single 2 y 1) u →
      ∀ (t Q : ℝ), 0 < Q →
        Summable (fun x : Fin d → ℤ => if Q ≤ coneWeight d q (x - y) then ‖u t x‖ ^ 2 else 0) ∧
          ∑' x : Fin d → ℤ, (if Q ≤ coneWeight d q (x - y) then ‖u t x‖ ^ 2 else 0) ≤
            min 1 (Real.exp (2 * |t| * coneRate d S h q) / Q ^ 2)

theorem statement_pin_ConeTail : ConeTailStatement = ConeTailStatement := rfl

/-- **CONE-A** The amplitude at every site: `|u(t, x)| ≤ min(1, exp(|t| B_q)/w_q(x − y))`. -/
def ConeAmplitudeStatement : Prop :=
  ∀ (d : ℕ) (S : Finset (Fin d → ℤ)) (h : (Fin d → ℤ) → ℂ), IsHermitianHopping d S h →
    ∀ (q : Fin d → ℝ), (∀ j, 0 < q j) →
    ∀ (y : Fin d → ℤ) (u : ℝ → LatticeL2 d), IsFiniteRangeSolution d S h (lp.single 2 y 1) u →
      ∀ (t : ℝ) (x : Fin d → ℤ),
        ‖u t x‖ ≤ min 1 (Real.exp (|t| * coneRate d S h q) / coneWeight d q (x - y))

theorem statement_pin_ConeAmplitude : ConeAmplitudeStatement = ConeAmplitudeStatement := rfl

/-- **CONE-X** The exponential majorant: for real `x ≥ 0` and `n`, `j` with `x/2^j < n + 2`, `exp x ≤ E_{n,j}(x)`. -/
def ConeExpStatement : Prop :=
  ∀ (x : ℝ) (n j : ℕ), 0 ≤ x → x / 2 ^ j < (n : ℝ) + 2 → Real.exp x ≤ coneExpMajorant x n j

theorem statement_pin_ConeExp : ConeExpStatement = ConeExpStatement := rfl

/-- **CONE-E** The composite statement of the proposed certificate kind `hop-tail` (no checker implements it): for
`h = c/D` on `S` (`c` Gaussian integers, `D > 0`) Hermitian, positive weights `q`, real `t` and `n`, `j` with
`2|t| B′_q/2^j < n + 2`, the unit datum at `y` has exactly one solution, and every solution satisfies, for every
`Q > 0`, `Σ_{x : w_q(x − y) ≥ Q} |u(t, x)|² ≤ min(1, E_{n,j}(2|t| B′_q)/Q²)` (the series converging), and at every
site `|u(t, x)| ≤ min(1, E_{n,j}(|t| B′_q)/w_q(x − y))`. -/
def HopTailStatement : Prop :=
  ∀ (d : ℕ) (S : Finset (Fin d → ℤ)) (h : (Fin d → ℤ) → ℂ) (c : (Fin d → ℤ) → GaussianInt) (D : ℕ), 0 < D →
    (∀ z ∈ S, h z = GaussianInt.toComplex (c z) / (D : ℂ)) → IsHermitianHopping d S h →
    ∀ (q : Fin d → ℝ), (∀ j, 0 < q j) →
    ∀ (y : Fin d → ℤ) (t : ℝ) (n j : ℕ), 2 * |t| * coneGaussRate d S c D q / 2 ^ j < (n : ℝ) + 2 →
      (∃! u : ℝ → LatticeL2 d, IsFiniteRangeSolution d S h (lp.single 2 y 1) u) ∧
      ∀ u : ℝ → LatticeL2 d, IsFiniteRangeSolution d S h (lp.single 2 y 1) u →
        (∀ Q : ℝ, 0 < Q →
          Summable (fun x : Fin d → ℤ => if Q ≤ coneWeight d q (x - y) then ‖u t x‖ ^ 2 else 0) ∧
            ∑' x : Fin d → ℤ, (if Q ≤ coneWeight d q (x - y) then ‖u t x‖ ^ 2 else 0) ≤
              min 1 (coneExpMajorant (2 * |t| * coneGaussRate d S c D q) n j / Q ^ 2)) ∧
        ∀ x : Fin d → ℤ,
          ‖u t x‖ ≤ min 1 (coneExpMajorant (|t| * coneGaussRate d S c D q) n j / coneWeight d q (x - y))

theorem statement_pin_HopTail : HopTailStatement = HopTailStatement := rfl

end OscInt.Statements
