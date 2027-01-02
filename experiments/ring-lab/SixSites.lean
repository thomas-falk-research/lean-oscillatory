/-
Copyright (c) 2026 Thomas Falk III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Falk III
SPDX-License-Identifier: Apache-2.0
-/

import OscInt

-- Independent detector check. The model below uses u' = i H u.
-- For physical input H is minus the physical Hamiltonian. Time retains its sign.
namespace SparseDetector

open OscInt.Statements

def offsets : Finset (Fin 1 → ℤ) := {![-2], ![-1], ![0], ![1], ![2]}
def coeff (z : Fin 1 → ℤ) : GaussianInt :=
  if z = ![-2] then ⟨-10, 6⟩ else
  if z = ![-1] then ⟨30, 15⟩ else
  if z = ![0] then ⟨-10, 0⟩ else
  if z = ![1] then ⟨30, -15⟩ else
  if z = ![2] then ⟨-10, -6⟩ else
  0
def source : Fin 1 → ℤ := ![-2]
def detector : Fin 1 → ℤ := ![-1]
noncomputable def hopping (z : Fin 1 → ℤ) : ℂ :=
  GaussianInt.toComplex (coeff z) / ((30 : ℕ) : ℂ)

theorem hermitian : IsHermitianHopping 1 offsets hopping := by
  have symm : ∀ z ∈ offsets, -z ∈ offsets ∧ coeff (-z) = star (coeff z) := by decide
  intro z hz
  obtain ⟨hz', he⟩ := symm z hz
  refine ⟨hz', ?_⟩
  unfold hopping
  rw [he, map_div₀, map_natCast]
  exact congrArg (fun t : ℂ => t / ((30 : ℕ) : ℂ)) (GaussianInt.toComplex_star (coeff z))

set_option maxHeartbeats 3000000 in
theorem detector_bounds :
    (∃! u : ℝ → LatticeL2 1,
      IsFiniteRangeSolution 1 offsets hopping (lp.single 2 source 1) u) ∧
    ∀ u : ℝ → LatticeL2 1, IsFiniteRangeSolution 1 offsets hopping (lp.single 2 source 1) u →
      let w := u (((1 : ℤ) : ℝ) / ((1000 : ℕ) : ℝ)) detector
      SparseContains 2 (500, 501) w.re ∧ SparseContains 2 (999, 1001) w.im ∧
        SparseContains 2 (1, 2) (‖w‖ ^ 2) := by
  apply OscInt.API.sparseEntry 1 offsets hopping coeff 30 (by decide) (fun _ _ => rfl)
    hermitian (1) 1000 (by decide) source detector 2 2 (500, 501) (999, 1001) (1, 2)
  have num : gaussTaylorNum 1 offsets coeff 30 (1) 1000 source 2 detector = ⟨901020, 1800360⟩ := by
    decide
  have total : (∑ z ∈ offsets, (|(coeff z).re| + |(coeff z).im| : ℤ)) = 132 := by decide
  unfold gaussMass
  rw [num, ← Int.cast_sum, total]
  norm_num [SparseFits, SparseCover, SparseSpan, sparseScale, max_def, min_def, abs_eq_max_neg,
    GaussianInt.toComplex_def', Complex.div_re, Complex.div_im, Complex.normSq_apply,
    hopRadius, Nat.factorial]

#print axioms detector_bounds
end SparseDetector

namespace SparseDetector
open OscInt.Statements

/-- Lift the six-site detector as defined in ORD-PERIOD. -/
noncomputable def ring : ℂ :=
  ∑' j, periodTerm offsets hopping ![6] source detector (1/1000) j

set_option maxHeartbeats 2000000 in
/-- A detector bound for this periodic recurrence at signed time 1/1000. -/
theorem device :
    Summable (periodTerm offsets hopping ![6] source detector (1/1000)) ∧
    (9999/20000000 ≤ ring.re ∧ ring.re ≤ 10021/20000000) ∧
    (19979/20000000 ≤ ring.im ∧ ring.im ≤ 20021/20000000) ∧
    (999/1000000000 ≤ ‖ring‖^2 ∧ ‖ring‖^2 ≤ 2001/1000000000) := by
  have hw : PeriodWindow offsets ![6] ![2] source detector 2 := by
    constructor
    · intro z hz i
      simp only [offsets, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl | rfl <;> fin_cases i <;> decide
    · intro i
      fin_cases i
      decide
  have hm := OscInt.FiniteRangePropagationAux.P1.mass_le 1 offsets hopping coeff 30
    (by decide) (fun _ _ => rfl)
  have sum : (∑ z ∈ offsets, (|(coeff z).re| + |(coeff z).im| : ℤ)) = 132 := by decide
  unfold gaussMass at hm
  rw [← Int.cast_sum, sum] at hm
  let M := hopMass 1 offsets hopping
  let X : ℝ := |(1/1000 : ℝ)| * M
  have hM : 0 ≤ M := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hx : X ≤ 1/200 := by
    unfold X M
    norm_num at hm ⊢
    linarith
  have hn : 0 ≤ X := mul_nonneg (abs_nonneg _) hM
  have h := OscInt.API.orderPeriod 1 offsets hopping ![6] ![2] source detector (1/1000) 2
    hermitian hw (hx.trans_lt (by norm_num))
  obtain ⟨u, hu, _⟩ := detector_bounds.1
  have a := detector_bounds.2 u hu
  norm_num [SparseContains, sparseScale] at a
  let v := u (1/1000) detector
  have close : ‖v - ring‖ ≤ 1/20000000 := by
    apply (h.2.2.2 u hu).trans
    change X ^ (2+1) / (((2+1 : ℕ).factorial : ℝ)) +
      X ^ (2+1) / (((2+1 : ℕ).factorial : ℝ) * (1-X/((2 : ℕ)+2 : ℝ))) ≤ _
    norm_num [Nat.factorial]
    have hc := pow_le_pow_left₀ hn hx 3
    have hp : 0 < 6 * (1-X/4) := by linarith
    have hq : X^3 / (6 * (1-X/4)) ≤ 1/40000000 :=
      (div_le_iff₀ hp).mpr (by linarith)
    linarith
  have re := (Complex.abs_re_le_norm (v - ring)).trans close
  have im := (Complex.abs_im_le_norm (v - ring)).trans close
  rw [Complex.sub_re, abs_le] at re
  rw [Complex.sub_im, abs_le] at im
  have norm := (abs_norm_sub_norm_le v ring).trans close
  rw [abs_le] at norm
  change (1/2000 ≤ v.re ∧ v.re ≤ 501/1000000) ∧
    (999/1000000 ≤ v.im ∧ v.im ≤ 1001/1000000) ∧
    (1/1000000 ≤ ‖v‖^2 ∧ ‖v‖^2 ≤ 1/500000) at a
  have hv : ‖v‖ ≤ 1/500 := by nlinarith [a.2.2.2]
  have hi := mul_le_mul_of_nonneg_right norm.2 (add_nonneg (norm_nonneg v) (norm_nonneg ring))
  have lo := mul_le_mul_of_nonneg_right norm.1 (add_nonneg (norm_nonneg v) (norm_nonneg ring))
  refine ⟨h.2.1, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith

#print axioms device
end SparseDetector
