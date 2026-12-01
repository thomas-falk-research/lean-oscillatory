/-
Copyright (c) 2026 Thomas Falk III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Falk III
SPDX-License-Identifier: Apache-2.0
-/
import Blueprint.ChebPropagation

/-! # Batch CHEB, part C1: the truncated exponential series as a Chebyshev sum

Proves `ChebPolyFacts`. First `(2X)^j = Σ_{k ≤ j} C(j, k) T_{j - 2k}` (integer indices) by induction on `j` from
`2X T_m = T_{m+1} + T_{m-1}` (`T_add_one`) and Pascal's rule; then the terms `k` and `j - k` are grouped by the fibres
of `k ↦ |j - 2k|` (`T_neg`, `Nat.choose_symm_of_eq_add`), giving `X^j = Σ_{n ≤ j} e_{j,n} T_n` with the weights of
`chebCoeff`; finally the double sum over `n ≤ j ≤ M` is exchanged (`Finset.sum_comm'`) to match `chebCoeff` exactly.
-/

namespace OscInt.ChebPropagationAux

open Polynomial Finset

/-- `2 X T_m = T_{m+1} + T_{m-1}` for every integer `m`. -/
theorem c1_two_X_mul_T (m : ℤ) :
    (2 * X : ℂ[X]) * Chebyshev.T ℂ m = Chebyshev.T ℂ (m + 1) + Chebyshev.T ℂ (m - 1) := by
  rw [Chebyshev.T_add_one]; ring

/-- Pascal step for a binomial sum of shifted terms. -/
theorem c1_pascal (F : ℤ → ℂ[X]) (j : ℕ) :
    ∑ k ∈ range (j + 1 + 1), ((j + 1).choose k : ℂ[X]) * F (((j + 1 : ℕ) : ℤ) - 2 * (k : ℤ)) =
      ∑ k ∈ range (j + 1),
        (j.choose k : ℂ[X]) * (F ((j : ℤ) - 2 * (k : ℤ) + 1) + F ((j : ℤ) - 2 * (k : ℤ) - 1)) := by
  rw [sum_range_succ']
  have h0 :
      ∑ k ∈ range (j + 1),
          ((j + 1).choose (k + 1) : ℂ[X]) * F (((j + 1 : ℕ) : ℤ) - 2 * ((k + 1 : ℕ) : ℤ)) =
        ∑ k ∈ range (j + 1), (j.choose k : ℂ[X]) * F (((j + 1 : ℕ) : ℤ) - 2 * ((k + 1 : ℕ) : ℤ)) +
          ∑ k ∈ range (j + 1),
            (j.choose (k + 1) : ℂ[X]) * F (((j + 1 : ℕ) : ℤ) - 2 * ((k + 1 : ℕ) : ℤ)) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    rw [Nat.choose_succ_succ, Nat.cast_add, add_mul]
  rw [h0]
  simp only [mul_add, sum_add_distrib]
  have h1 :
      ∑ k ∈ range (j + 1), (j.choose k : ℂ[X]) * F (((j + 1 : ℕ) : ℤ) - 2 * ((k + 1 : ℕ) : ℤ)) =
        ∑ k ∈ range (j + 1), (j.choose k : ℂ[X]) * F ((j : ℤ) - 2 * (k : ℤ) - 1) := by
    refine sum_congr rfl fun k _ => ?_
    congr 2; push_cast; ring
  have h2 :
      ∑ k ∈ range (j + 1), (j.choose (k + 1) : ℂ[X]) * F (((j + 1 : ℕ) : ℤ) - 2 * ((k + 1 : ℕ) : ℤ)) =
        ∑ k ∈ range j, (j.choose (k + 1) : ℂ[X]) * F ((j : ℤ) - 2 * ((k + 1 : ℕ) : ℤ) + 1) := by
    rw [sum_range_succ, Nat.choose_succ_self]
    simp only [Nat.cast_zero, zero_mul, add_zero]
    refine sum_congr rfl fun k _ => ?_
    congr 2; push_cast; ring
  have h3 : ∑ k ∈ range (j + 1), (j.choose k : ℂ[X]) * F ((j : ℤ) - 2 * (k : ℤ) + 1) =
      ∑ k ∈ range j, (j.choose (k + 1) : ℂ[X]) * F ((j : ℤ) - 2 * ((k + 1 : ℕ) : ℤ) + 1) +
        F ((j : ℤ) + 1) := by
    rw [sum_range_succ']
    simp
  rw [h1, h2, h3]
  simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, CharP.cast_eq_zero, mul_zero, sub_zero]
  push_cast
  ring

/-- `(2X)^j = Σ_{k ≤ j} C(j, k) T_{j - 2k}` with integer indices. -/
theorem c1_two_X_pow (j : ℕ) :
    (2 * X : ℂ[X]) ^ j =
      ∑ k ∈ range (j + 1), (j.choose k : ℂ[X]) * Chebyshev.T ℂ ((j : ℤ) - 2 * (k : ℤ)) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [c1_pascal, pow_succ, ih, sum_mul]
    refine sum_congr rfl fun k _ => ?_
    rw [mul_assoc, mul_comm _ (2 * X), c1_two_X_mul_T]

/-- Grouping `k` with `j - k`: the binomial sum of `T_{j - 2k}` as a sum over `n ≤ j` with weights. -/
theorem c1_group (j : ℕ) :
    ∑ k ∈ range (j + 1), (j.choose k : ℂ[X]) * Chebyshev.T ℂ ((j : ℤ) - 2 * (k : ℤ)) =
      ∑ n ∈ range (j + 1),
        C (if Even (j - n) then ((if n = 0 then 1 else 2 : ℕ) : ℂ) * ((j.choose ((j - n) / 2) : ℕ) : ℂ)
          else 0) * Chebyshev.T ℂ (n : ℤ) := by
  have hmap : ∀ k ∈ range (j + 1), ((j : ℤ) - 2 * (k : ℤ)).natAbs ∈ range (j + 1) := by
    intro k hk
    simp only [mem_range] at hk ⊢
    omega
  rw [← sum_fiberwise_of_maps_to hmap]
  refine sum_congr rfl fun n hn => ?_
  simp only [mem_range] at hn
  by_cases he : Even (j - n)
  · rw [Nat.even_iff] at he
    rw [ite_eq_left (Nat.even_iff.mpr he)]
    by_cases h0 : n = 0
    · subst h0
      have hs : (range (j + 1)).filter (fun k : ℕ => ((j : ℤ) - 2 * (k : ℤ)).natAbs = 0) = {j / 2} := by
        ext k
        simp only [mem_filter, mem_range, mem_singleton]
        omega
      rw [hs, sum_singleton, ite_eq_left rfl, show (j : ℤ) - 2 * ((j / 2 : ℕ) : ℤ) = ((0 : ℕ) : ℤ) by omega]
      simp
    · have hne : (j - n) / 2 ≠ (j + n) / 2 := by omega
      have hs : (range (j + 1)).filter (fun k : ℕ => ((j : ℤ) - 2 * (k : ℤ)).natAbs = n) =
          {(j - n) / 2, (j + n) / 2} := by
        ext k
        simp only [mem_filter, mem_range, mem_insert, mem_singleton]
        omega
      rw [hs, sum_pair hne, ite_eq_right h0,
        show (j : ℤ) - 2 * (((j - n) / 2 : ℕ) : ℤ) = (n : ℤ) by omega,
        show (j : ℤ) - 2 * (((j + n) / 2 : ℕ) : ℤ) = -(n : ℤ) by omega, Chebyshev.T_neg,
        Nat.choose_symm_of_eq_add (show j = (j + n) / 2 + (j - n) / 2 by omega)]
      simp only [map_mul, map_natCast]
      push_cast
      ring
  · rw [ite_eq_right he, map_zero, zero_mul]
    refine sum_eq_zero fun k hk => ?_
    rw [Nat.even_iff] at he
    simp only [mem_filter, mem_range] at hk
    omega

/-- `X^j = Σ_{n ≤ j, j - n even} w_n C(j, (j - n)/2) 2^{-j} T_n` in `ℂ[X]`. -/
theorem c1_X_pow (j : ℕ) :
    (X : ℂ[X]) ^ j =
      ∑ n ∈ range (j + 1),
        C (if Even (j - n) then ((if n = 0 then 1 else 2 : ℕ) : ℂ) * ((j.choose ((j - n) / 2) : ℕ) : ℂ) /
            (2 : ℂ) ^ j else 0) * Chebyshev.T ℂ (n : ℤ) := by
  have h2 : (X : ℂ[X]) ^ j = C (((2 : ℂ) ^ j)⁻¹) * (2 * X) ^ j := by
    rw [mul_pow, ← mul_assoc, show (2 : ℂ[X]) ^ j = C ((2 : ℂ) ^ j) by rw [C_pow, map_ofNat], ← C_mul,
      inv_mul_cancel₀ (pow_ne_zero _ two_ne_zero), C_1, one_mul]
  rw [h2, c1_two_X_pow, c1_group, mul_sum]
  refine sum_congr rfl fun n _ => ?_
  rw [← mul_assoc, ← C_mul]
  congr 2
  split_ifs <;> ring

/-- **C1** The truncated exponential series is the Chebyshev sum with the coefficients `chebCoeff`. -/
theorem chebPolyFacts : OscInt.Blueprint.ChebPropagation.ChebPolyFacts := by
  intro a M
  have step1 :
      ∑ j ∈ range (M + 1),
          C ((Complex.I * (a : ℂ)) ^ j / (j.factorial : ℂ)) * (X : ℂ[X]) ^ j =
        ∑ j ∈ range (M + 1), ∑ n ∈ range (j + 1),
          C ((Complex.I * (a : ℂ)) ^ j / (j.factorial : ℂ) *
            (if Even (j - n) then ((if n = 0 then 1 else 2 : ℕ) : ℂ) * ((j.choose ((j - n) / 2) : ℕ) : ℂ) /
              (2 : ℂ) ^ j else 0)) * Chebyshev.T ℂ (n : ℤ) := by
    refine sum_congr rfl fun j _ => ?_
    rw [c1_X_pow, mul_sum]
    refine sum_congr rfl fun n _ => ?_
    rw [C_mul, mul_assoc]
  rw [step1, sum_comm' (t' := range (M + 1)) (s' := fun n => Icc n M)]
  · refine sum_congr rfl fun n _ => ?_
    rw [← sum_mul, ← map_sum]
    congr 2
    unfold OscInt.Statements.chebCoeff
    refine sum_congr rfl fun j _ => ?_
    split_ifs <;> ring
  · intro j n
    simp only [mem_range, mem_Icc]
    omega

end OscInt.ChebPropagationAux
