/-
Copyright (c) 2026 Thomas Falk III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Falk III
SPDX-License-Identifier: Apache-2.0
-/
import OscInt.Statements.FiniteRangePropagation

/-!
# Batch SPARSE. Signed sparse series and an independent detector test

See the three specifications under "Batch SPARSE" in docs/statements.md. The numerical
method and its paper argument predate this file. The two levels have distinct hypotheses.
The first bounds a series given a correct term decomposition. The last tests endpoints
against an infinite-lattice evolution without relying on that decomposition.
-/

namespace OscInt.Statements

/-- A retained index is in the window. The exact term is a product there, zero at every gap.
The rotation counts as a factor. No assumption about the approximate factors outside S. -/
def SparseWindow (m N : ℕ) (g : ℝ) (S : Finset ℤ) (f : ℤ → ℂ) (A B : ℤ → Fin m → ℂ) : Prop :=
  0 < g ∧ (∀ k ∈ S, k.natAbs ≤ N) ∧
  (∀ k : ℤ, k.natAbs ≤ N → f k = if k ∈ S then ∏ j, A k j else 0) ∧
  ∀ k ∈ S, ∀ j, ‖A k j‖ ≤ 1 ∧ ‖A k j - B k j‖ ≤ 3 / g

/-- The majorant is required on both sides of the window, beginning with the first omitted order. -/
def SparseExterior (N : ℕ) (x : ℝ) (f : ℤ → ℂ) : Prop :=
  0 ≤ x ∧ x < (N : ℝ) + 2 ∧
  ∀ k : ℤ, N < k.natAbs → ‖f k‖ ≤ x ^ k.natAbs / (k.natAbs.factorial : ℝ)

/-- **SPARSE-TAIL** A one-free-order complex series is summable and its sparse product approximation
has a two-sided factorial tail plus the accumulated factor error. -/
def SparseTailStatement : Prop :=
  ∀ (m N : ℕ) (g x : ℝ) (S : Finset ℤ) (f : ℤ → ℂ) (A B : ℤ → Fin m → ℂ),
    SparseWindow m N g S f A B → SparseExterior N x f →
    Summable f ∧
      ‖(∑' k, f k) - ∑ k ∈ S, ∏ j, B k j‖ ≤
        2 * x ^ (N + 1) / (((N + 1).factorial : ℝ) * (1 - x / ((N : ℝ) + 2))) +
          (S.card : ℝ) * ((1 + 3 / g) ^ m - 1)

theorem statement_pin_SparseTail : SparseTailStatement = SparseTailStatement := rfl

/-- Integer ticks divided by this scale give the two endpoints of each interval. -/
def sparseScale (p : ℕ) : ℕ := 10 ^ (p + 4)

/-- Independent of the producer's choice of floor or ceiling operations. -/
def SparseSpan (q : ℤ × ℤ) : Prop := q.1 ≤ q.2 ∧ q.2 - q.1 ≤ 10000

/-- The decoded tick interval covers both ends of the required range. -/
def SparseCover (p : ℕ) (q : ℤ × ℤ) (lo hi : ℝ) : Prop :=
  SparseSpan q ∧ (q.1 : ℝ) / sparseScale p ≤ lo ∧ hi ≤ (q.2 : ℝ) / sparseScale p

/-- Sufficient endpoint checks for the two coordinates and their squared modulus.
The lower square contribution vanishes on each coordinate interval crossing zero. -/
def SparseFits (p : ℕ) (R I P : ℤ × ℤ) (C : ℂ) (r : ℝ) : Prop :=
  1 ≤ p ∧ p ≤ 18 ∧ 0 ≤ r ∧ 0 ≤ P.1 ∧ P.2 ≤ (sparseScale p : ℤ) ∧
  SparseCover p R (max (-1) (C.re - r)) (min 1 (C.re + r)) ∧
  SparseCover p I (max (-1) (C.im - r)) (min 1 (C.im + r)) ∧
  SparseCover p P ((max 0 (|C.re| - r)) ^ 2 + (max 0 (|C.im| - r)) ^ 2)
    (min 1 ((|C.re| + r) ^ 2 + (|C.im| + r) ^ 2))

/-- Both endpoints are inclusive. The bound is on full width after rounding. -/
def SparseContains (p : ℕ) (q : ℤ × ℤ) (v : ℝ) : Prop :=
  (q.1 : ℝ) / sparseScale p ≤ v ∧ v ≤ (q.2 : ℝ) / sparseScale p ∧
    (q.2 : ℝ) / sparseScale p - (q.1 : ℝ) / sparseScale p ≤ 1 / (10 : ℝ) ^ p

/-- **SPARSE-BOX** For any amplitude of modulus at most one, verified tick endpoints around an
approximate complex centre enclose both components and the probability with the requested widths. -/
def SparseBoxStatement : Prop :=
  ∀ (p : ℕ) (R I P : ℤ × ℤ) (C : ℂ) (r : ℝ), SparseFits p R I P C r →
    ∀ w : ℂ, ‖w‖ ≤ 1 → |w.re - C.re| ≤ r → |w.im - C.im| ≤ r →
      SparseContains p R w.re ∧ SparseContains p I w.im ∧ SparseContains p P (‖w‖ ^ 2)

theorem statement_pin_SparseBox : SparseBoxStatement = SparseBoxStatement := rfl

/-- **SPARSE-ENTRY** A proposed sparse output passing the independent Gaussian Taylor test encloses
the real part, imaginary part and probability of the unique infinite-lattice solution at signed time. -/
def SparseEntryStatement : Prop :=
  ∀ (d : ℕ) (S : Finset (Fin d → ℤ)) (h : (Fin d → ℤ) → ℂ) (c : (Fin d → ℤ) → GaussianInt)
    (D : ℕ), 0 < D → (∀ z ∈ S, h z = GaussianInt.toComplex (c z) / (D : ℂ)) →
    IsHermitianHopping d S h → ∀ (a : ℤ) (b : ℕ), 0 < b →
    ∀ (y x : Fin d → ℤ) (N p : ℕ) (R I P : ℤ × ℤ),
      SparseFits p R I P
        (GaussianInt.toComplex (gaussTaylorNum d S c D a b y N x) /
          (((b * D : ℕ) : ℂ) ^ N * (N.factorial : ℂ)))
        (hopRadius (gaussMass d S c D) ((a : ℝ) / (b : ℝ)) N) →
      (∃! u : ℝ → LatticeL2 d, IsFiniteRangeSolution d S h (lp.single 2 y 1) u) ∧
      ∀ u : ℝ → LatticeL2 d, IsFiniteRangeSolution d S h (lp.single 2 y 1) u →
        let w := u ((a : ℝ) / (b : ℝ)) x
        SparseContains p R w.re ∧ SparseContains p I w.im ∧ SparseContains p P (‖w‖ ^ 2)

theorem statement_pin_SparseEntry : SparseEntryStatement = SparseEntryStatement := rfl

end OscInt.Statements
