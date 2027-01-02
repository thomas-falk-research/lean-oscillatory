/-
Copyright (c) 2026 Thomas Falk III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Falk III
SPDX-License-Identifier: Apache-2.0
-/
import OscInt.Statements.SparseSeries

/-! # SPARSE-READ. Point estimates and absolute error bars from the signed tick intervals
See docs/statements.md, Batch SPARSE. The original statement and control layer stay frozen.
-/

namespace OscInt.Statements

/-- The candidate lies in the unit disk and each coordinate is within the tolerance. -/
def SparseNear (C : ℂ) (r : ℝ) (w : ℂ) : Prop :=
  ‖w‖ ≤ 1 ∧ |w.re - C.re| ≤ r ∧ |w.im - C.im| ≤ r

/-- Inclusive endpoints, full width, exact midpoint and half width, also for odd tick widths. -/
def SparseReading (p : ℕ) (q : ℤ × ℤ) (v : ℝ) : Prop :=
  SparseContains p q v ∧
    |v - ((q.1 : ℝ) + (q.2 : ℝ)) / (2 * sparseScale p)| ≤
      ((q.2 : ℝ) - (q.1 : ℝ)) / (2 * sparseScale p) ∧
    ((q.2 : ℝ) - (q.1 : ℝ)) / (2 * sparseScale p) ≤ 1 / (2 * (10 : ℝ) ^ p)

/-- **SPARSE-READ** Supersedes SparseBoxStatement. Checked intervals and midpoint error bars
for the real part, imaginary part and squared modulus of any compatible amplitude. -/
def SparseReadStatement : Prop :=
  ∀ (p : ℕ) (R I P : ℤ × ℤ) (C : ℂ) (r : ℝ), SparseFits p R I P C r →
    ∀ w : ℂ, SparseNear C r w →
      SparseReading p R w.re ∧ SparseReading p I w.im ∧ SparseReading p P (‖w‖ ^ 2)

theorem statement_pin_SparseRead : SparseReadStatement = SparseReadStatement := rfl

end OscInt.Statements
