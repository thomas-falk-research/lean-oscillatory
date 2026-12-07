import Mathlib.Tactic

namespace Placement

/-- Upper tail of independent Bernoulli launches, by conditioning on the first click. -/
def tail (p : ℝ) : ℕ → ℕ → ℝ
  | 0, 0 => 1
  | 0, _+1 => 0
  | _+1, 0 => 1
  | n+1, k+1 => (1-p)*tail p n (k+1) + p*tail p n k

theorem tail_range (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) (n k : ℕ) :
    0 ≤ tail p n k ∧ tail p n k ≤ 1 := by
  induction n generalizing k with
  | zero => cases k <;> norm_num [tail]
  | succ n ih =>
    cases k with
    | zero => norm_num [tail]
    | succ k =>
      simp only [tail]
      have a := ih (k+1)
      have b := ih k
      constructor
      · exact add_nonneg (mul_nonneg (by linarith) a.1) (mul_nonneg hp b.1)
      · nlinarith [mul_nonneg (sub_nonneg.mpr hp') (sub_nonneg.mpr a.2),
                    mul_nonneg hp (sub_nonneg.mpr b.2)]

theorem threshold_monotone (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) (n k : ℕ) :
    tail p n (k+1) ≤ tail p n k := by
  induction n generalizing k with
  | zero => cases k <;> norm_num [tail]
  | succ n ih =>
    cases k with
    | zero => exact (tail_range p hp hp' (n+1) 1).2
    | succ k =>
      simp only [tail]
      exact add_le_add (mul_le_mul_of_nonneg_left (ih (k+1)) (by linarith))
        (mul_le_mul_of_nonneg_left (ih k) hp)

theorem probability_monotone (p q : ℝ) (hp : 0 ≤ p) (hpq : p ≤ q) (hq : q ≤ 1) (n k : ℕ) :
    tail p n k ≤ tail q n k := by
  induction n generalizing k with
  | zero => cases k <;> simp [tail]
  | succ n ih =>
    cases k with
    | zero => simp [tail]
    | succ k =>
      simp only [tail]
      calc _ ≤ (1-p)*tail q n (k+1) + p*tail q n k :=
              add_le_add (mul_le_mul_of_nonneg_left (ih (k+1)) (by linarith))
                (mul_le_mul_of_nonneg_left (ih k) hp)
           _ ≤ _ := by
              have h := threshold_monotone q (by linarith) hq n k
              nlinarith [mul_nonneg (sub_nonneg.mpr hpq) (sub_nonneg.mpr h)]

/-- A rule declares high at k or more clicks. Both conditional errors meet alpha. -/
theorem endpoint_decision (n k : ℕ) (pLow u l pHigh alpha : ℝ)
    (h0 : 0 ≤ pLow) (h1 : pLow ≤ u) (h2 : u ≤ 1) (h3 : 0 ≤ l)
    (h4 : l ≤ pHigh) (h5 : pHigh ≤ 1)
    (hLow : tail u n k ≤ alpha) (hHigh : 1-tail l n k ≤ alpha) :
    tail pLow n k ≤ alpha ∧ 1-tail pHigh n k ≤ alpha := by
  exact ⟨(probability_monotone pLow u h0 h1 h2 n k).trans hLow,
    by linarith [probability_monotone l pHigh h3 h4 h5 n k]⟩

/-- If the data law agrees, the probability of either declaration agrees. -/
theorem same_law_obstruction (declareA alpha : ℝ) (h : alpha < 1/2) :
    alpha < declareA ∨ alpha < 1-declareA := by
  by_cases he : alpha < declareA
  · exact Or.inl he
  · exact Or.inr (by linarith)

/-- Endpoint probabilities after dark counts and efficiency. -/
def click (d e p : ℝ) := d+(1-d)*e*p
theorem paired_offset_cancel (d e p q : ℝ) : click d e p-click d e q = (1-d)*e*(p-q) := by
  unfold click; ring

#print axioms endpoint_decision
#print axioms same_law_obstruction
#print axioms paired_offset_cancel
end Placement
