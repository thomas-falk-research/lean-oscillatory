/-
Copyright (c) 2026 Thomas Falk III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Falk III
SPDX-License-Identifier: Apache-2.0
-/
import OscInt.Statements.SparseReading

/-! # Interfaces for the SPARSE route in docs/proof-SPARSE.md -/

namespace OscInt.Blueprint.SparseSeries

open OscInt.Statements

/-- S1. Remove the window before estimating either half of the integer line. -/
def ExteriorFacts : Prop :=
  ∀ (N : ℕ) (x : ℝ) (v : ℤ → ℂ), SparseExterior N x v →
    (∀ k : ℤ, k.natAbs ≤ N → v k = 0) →
    Summable v ∧ ‖∑' k, v k‖ ≤
      2 * x ^ (N + 1) / (((N + 1).factorial : ℝ) * (1 - x / ((N : ℝ) + 2)))

/-- S2. A row of factors, with no unit bound on the perturbed factors. -/
def ProductFacts : Prop :=
  ∀ (m : ℕ) (ε : ℝ) (A B : Fin m → ℂ), 0 ≤ ε →
    (∀ j, ‖A j‖ ≤ 1 ∧ ‖A j - B j‖ ≤ ε) →
    ‖(∏ j, A j) - ∏ j, B j‖ ≤ (1 + ε) ^ m - 1

/-- S3. Clipping and squaring before choosing ticks. -/
def GeometryFacts : Prop :=
  ∀ (C w : ℂ) (r : ℝ), SparseNear C r w →
    (max (-1) (C.re - r) ≤ w.re ∧ w.re ≤ min 1 (C.re + r)) ∧
    (max (-1) (C.im - r) ≤ w.im ∧ w.im ≤ min 1 (C.im + r)) ∧
    ((max 0 (|C.re| - r)) ^ 2 + (max 0 (|C.im| - r)) ^ 2 ≤ ‖w‖ ^ 2 ∧
      ‖w‖ ^ 2 ≤ min 1 ((|C.re| + r) ^ 2 + (|C.im| + r) ^ 2))

/-- S4. Decoding an arbitrary signed tick interval. -/
def DecodeFacts : Prop :=
  ∀ (p : ℕ) (q : ℤ × ℤ) (lo hi v : ℝ), SparseCover p q lo hi →
    lo ≤ v ∧ v ≤ hi → SparseReading p q v

end OscInt.Blueprint.SparseSeries
