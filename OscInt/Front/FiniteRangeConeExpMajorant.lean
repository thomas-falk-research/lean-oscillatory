/-
Copyright (c) 2026 Thomas Falk III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Falk III
SPDX-License-Identifier: Apache-2.0
-/
import Blueprint.FiniteRangeCone
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Batch CONE, part K4: the exponential majorant (CONE-X)

Route `docs/proof-CONE.md`, part K4; interface `Blueprint/FiniteRangeCone.lean` (`ExpMajorantFacts`). For
`0 ≤ y < n + 2` the series `exp y = Σ_k y^k/k!` is split at `n + 1` (`Summable.sum_add_tsum_nat_add`); by
`(n + 1)! (n + 2)^m ≤ (n + 1 + m)!` (`Nat.factorial_mul_pow_le_factorial`) the tail is at most the geometric series
`y^{n+1}/(n+1)! Σ_m (y/(n + 2))^m`. Then `exp x = exp(x/2^j)^{2^j}` (`Real.exp_nat_mul`) and monotonicity of the power.
-/

namespace OscInt.FiniteRangeConeAux

open OscInt.Statements OscInt.Blueprint.FiniteRangeCone

/-- The series of the real exponential. -/
theorem hasSum_pow_div_factorial_exp (y : ℝ) : HasSum (fun k : ℕ => y ^ k / (k.factorial : ℝ)) (Real.exp y) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp y

/-- A tail term of the exponential series is at most a term of a geometric series. -/
theorem exp_tail_term_le (y : ℝ) (n m : ℕ) (hy : 0 ≤ y) :
    y ^ (m + (n + 1)) / ((m + (n + 1)).factorial : ℝ) ≤
      y ^ (n + 1) / ((n + 1).factorial : ℝ) * (y / ((n : ℝ) + 2)) ^ m := by
  have hfac : (((n + 1).factorial : ℝ)) * ((n : ℝ) + 2) ^ m ≤ ((m + (n + 1)).factorial : ℝ) := by
    have h := Nat.factorial_mul_pow_le_factorial (m := n + 1) (n := m)
    rw [add_comm (n + 1) m] at h
    have h' : (((n + 1).factorial * (n + 1 + 1) ^ m : ℕ) : ℝ) ≤ ((m + (n + 1)).factorial : ℝ) := by
      exact_mod_cast h
    have hc : (((n + 1 + 1 : ℕ)) : ℝ) = (n : ℝ) + 2 := by push_cast; ring
    rwa [Nat.cast_mul, Nat.cast_pow, hc] at h'
  have hpos : (0 : ℝ) < ((n + 1).factorial : ℝ) * ((n : ℝ) + 2) ^ m := by positivity
  have heq : y ^ (n + 1) / ((n + 1).factorial : ℝ) * (y / ((n : ℝ) + 2)) ^ m =
      y ^ (m + (n + 1)) / (((n + 1).factorial : ℝ) * ((n : ℝ) + 2) ^ m) := by
    rw [div_pow, div_mul_div_comm, ← pow_add, add_comm (n + 1) m]
  rw [heq]
  exact div_le_div_of_nonneg_left (pow_nonneg hy _) hpos hfac

/-- The base inequality: for `0 ≤ y < n + 2`, `exp y ≤ Σ_{k ≤ n} y^k/k! + y^{n+1}/((n+1)! (1 − y/(n + 2)))`. -/
theorem exp_le_sum_add_geometric (y : ℝ) (n : ℕ) (hy : 0 ≤ y) (hlt : y < (n : ℝ) + 2) :
    Real.exp y ≤ ∑ k ∈ Finset.range (n + 1), y ^ k / (k.factorial : ℝ) +
      y ^ (n + 1) / (((n + 1).factorial : ℝ) * (1 - y / ((n : ℝ) + 2))) := by
  have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hr0 : 0 ≤ y / ((n : ℝ) + 2) := div_nonneg hy hn.le
  have hr1 : y / ((n : ℝ) + 2) < 1 := (div_lt_one hn).2 hlt
  have hs := hasSum_pow_div_factorial_exp y
  have hsplit := hs.summable.sum_add_tsum_nat_add (n + 1)
  have hgeo := (hasSum_geometric_of_lt_one hr0 hr1).mul_left (y ^ (n + 1) / ((n + 1).factorial : ℝ))
  have htail : ∑' m : ℕ, y ^ (m + (n + 1)) / ((m + (n + 1)).factorial : ℝ) ≤
      y ^ (n + 1) / ((n + 1).factorial : ℝ) * (1 - y / ((n : ℝ) + 2))⁻¹ :=
    hasSum_le (fun m => exp_tail_term_le y n m hy) ((summable_nat_add_iff (n + 1)).2 hs.summable).hasSum hgeo
  rw [← hs.tsum_eq, ← hsplit, ← div_div, div_eq_mul_inv _ (1 - y / ((n : ℝ) + 2))]
  exact add_le_add le_rfl htail

/-- **K4**, the exact blueprint type (CONE-X). -/
theorem expMajorantFacts : ExpMajorantFacts := by
  intro x n j hx hlt
  have h2 : (0 : ℝ) < 2 ^ j := by positivity
  have hbase := exp_le_sum_add_geometric (x / 2 ^ j) n (div_nonneg hx h2.le) hlt
  have hexp : Real.exp x = Real.exp (x / 2 ^ j) ^ (2 ^ j) := by
    rw [← Real.exp_nat_mul, Nat.cast_pow, Nat.cast_ofNat, mul_div_cancel₀ _ h2.ne']
  rw [coneExpMajorant, hexp]
  exact pow_le_pow_left₀ (Real.exp_pos _).le hbase _

end OscInt.FiniteRangeConeAux
