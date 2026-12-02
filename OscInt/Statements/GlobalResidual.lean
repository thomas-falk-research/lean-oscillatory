/-
Copyright (c) 2026 Thomas Falk III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Falk III
SPDX-License-Identifier: Apache-2.0
-/
import OscInt.Statements.FiniteRangePropagation

/-!
# Batch RESG: global residual bounds for polynomial candidates of the finite-range lattice group (statements only)

Mathematics: `docs/statements.md`, "Batch RESG". Written, stamped and blind-reviewed before any Lean proof of these
statements exists (`CONTRIBUTING.md`; `docs/lessons.md`, rule 1). A route on paper is older: the external research
packet of 2026-12-01 (mathematical-extension addendum, part B), recorded with the lead's own derivation in
`review/2026-12-02-session21-packet-answers.md` (section 3). Every statement reuses the frozen definitions of batch
FRG (`hopApply`, `IsHermitianHopping`, `IsFiniteRangeSolution`, `LatticeL2`), whose statements are machine-checked
as stated.

Setting: `u` solves `u′ = i H u`, `u(0) = f`; `t` is a real time and `s ∈ [0, 1]` a normalised time, so that
`s ↦ u(s t)` has generator `i t H`. A candidate is a polynomial `V(s) = Σ_{j ≤ N} s^j v_j` whose coefficients `v_j`
vanish outside a finite set `T` of sites. Its residual is `V′ − i t H V = Σ_{j ≤ N} s^j r_j` with
`r_j = (j + 1) v_{j+1} − i t H v_j` and `v_{N+1} = 0`; every `r_j` vanishes outside `T ∪ (T + S)`.
* RES-G `ResidualGramStatement`: for Hermitian `h` and `s ∈ [0, 1]`,
  `‖u(s t) − V(s)‖ ≤ ‖f − v_0‖ + √(s E)`, `E = Σ_{j,k ≤ N} Re⟨r_j, r_k⟩/(j + k + 1) = ∫₀¹ ‖Σ_j σ^j r_j‖² dσ`.
* RES-B `ResidualBernsteinStatement`: for Hermitian `h`, `‖u(t) − V(1)‖ ≤ ‖f − v_0‖ + (Σ_{i ≤ N} ‖b_i‖)/(N + 1)`,
  `b_i = Σ_{k ≤ i} C(i,k)/C(N,k) · r_k` the Bernstein coefficients of the residual.
* RES-D `ResidualDualStatement`: for a second polynomial `W(s) = Σ_{j ≤ M} s^j w_j` with coefficients vanishing
  outside a finite `T′`, residual coefficients `ρ_j` and energy `D`, and the functional `g = W(1)`:
  `|⟨g, u(t)⟩ − (⟨g, V(1)⟩ + ⟨w_0, f − v_0⟩ − Σ_{j ≤ M, k ≤ N} ⟨w_j, r_k⟩/(j + k + 1))| ≤ √D (‖f − v_0‖ + √(E/2))`.

Modelling choices: the infinite lattice `ℤ^d` only (no finite device, open or periodic box); scalar hopping; one
time cell (no piecewise candidate, no jump terms); `⟨a, b⟩ = Σ_x conj(a(x)) b(x)`; norms of finitely supported
functions are written as finite sums; `d = 0`, `S = ∅`, `N = 0`, `t = 0` and `t < 0` are included. The statements
bound a candidate that is given; they say nothing about how to find one, about any program, or about a certificate
kind.
-/

namespace OscInt.Statements

/-- The element of `ℓ²(ℤ^d)` with coordinates `c` on the finite set `T` and `0` elsewhere. -/
noncomputable def finiteL2 (d : ℕ) (T : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ) : LatticeL2 d :=
  ∑ x ∈ T, lp.single 2 x (c x)

/-- The sites where a residual coefficient can be nonzero: `T ∪ (T + S)`. -/
def resSupport (d : ℕ) (S T : Finset (Fin d → ℤ)) : Finset (Fin d → ℤ) :=
  T ∪ Finset.image₂ (· + ·) T S

/-- The residual coefficient `r_j = (j + 1) v_{j+1} − i t H v_j` of the candidate `Σ_{j ≤ N} s^j v_j`, with
`v_{N+1} = 0`. -/
noncomputable def resCoeff (d : ℕ) (S : Finset (Fin d → ℤ)) (h : (Fin d → ℤ) → ℂ) (t : ℝ) (N : ℕ)
    (v : ℕ → (Fin d → ℤ) → ℂ) (j : ℕ) (x : Fin d → ℤ) : ℂ :=
  (if j < N then ((j : ℂ) + 1) * v (j + 1) x else 0) - Complex.I * t * hopApply d S h (v j) x

/-- The pairing `Σ_{j ≤ M, k ≤ N} Σ_{x ∈ P} conj(a_j(x)) b_k(x)/(j + k + 1)`, which is `∫₀¹ ⟨A(σ), B(σ)⟩ dσ` for the
polynomials `A = Σ σ^j a_j`, `B = Σ σ^k b_k` with coefficients vanishing outside `P`. -/
noncomputable def polyPairing (d : ℕ) (P : Finset (Fin d → ℤ)) (M N : ℕ) (a b : ℕ → (Fin d → ℤ) → ℂ) : ℂ :=
  ∑ j ∈ Finset.range (M + 1), ∑ k ∈ Finset.range (N + 1),
    (∑ x ∈ P, (starRingEnd ℂ) (a j x) * b k x) / ((j + k + 1 : ℕ) : ℂ)

/-- The residual energy `E = Σ_{j,k ≤ N} Re⟨r_j, r_k⟩/(j + k + 1)` of the candidate `v` on `T`. -/
noncomputable def resEnergy (d : ℕ) (S : Finset (Fin d → ℤ)) (h : (Fin d → ℤ) → ℂ) (t : ℝ) (N : ℕ)
    (T : Finset (Fin d → ℤ)) (v : ℕ → (Fin d → ℤ) → ℂ) : ℝ :=
  (polyPairing d (resSupport d S T) N N (resCoeff d S h t N v) (resCoeff d S h t N v)).re

/-- The Bernstein coefficient `b_i = Σ_{k ≤ i} C(i,k)/C(N,k) · r_k` of the residual, for `i ≤ N`. -/
noncomputable def resBernstein (d : ℕ) (S : Finset (Fin d → ℤ)) (h : (Fin d → ℤ) → ℂ) (t : ℝ) (N : ℕ)
    (v : ℕ → (Fin d → ℤ) → ℂ) (i : ℕ) (x : Fin d → ℤ) : ℂ :=
  ∑ k ∈ Finset.range (i + 1), ((i.choose k : ℂ) / (N.choose k : ℂ)) * resCoeff d S h t N v k x

/-- **RES-G** Global residual bound: for a Hermitian hopping, a solution `u` with datum `f`, a real `t` and a
polynomial candidate `Σ_{j ≤ N} s^j v_j` with coefficients vanishing outside the finite set `T`, for every
`s ∈ [0, 1]`: `‖u(s t) − Σ_j s^j v_j‖ ≤ ‖f − v_0‖ + √(s E)` in `ℓ²(ℤ^d)`, `E` the residual energy. -/
def ResidualGramStatement : Prop :=
  ∀ (d : ℕ) (S : Finset (Fin d → ℤ)) (h : (Fin d → ℤ) → ℂ), IsHermitianHopping d S h →
    ∀ (f : LatticeL2 d) (u : ℝ → LatticeL2 d), IsFiniteRangeSolution d S h f u →
      ∀ (t : ℝ) (N : ℕ) (T : Finset (Fin d → ℤ)) (v : ℕ → (Fin d → ℤ) → ℂ), (∀ j x, x ∉ T → v j x = 0) →
        ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
          ‖u (s * t) - finiteL2 d T (fun x => ∑ j ∈ Finset.range (N + 1), (s : ℂ) ^ j * v j x)‖ ≤
            ‖f - finiteL2 d T (v 0)‖ + Real.sqrt (s * resEnergy d S h t N T v)

theorem statement_pin_ResidualGram : ResidualGramStatement = ResidualGramStatement := rfl

/-- **RES-B** Bernstein residual bound at the end of the cell: under the hypotheses of RES-G,
`‖u(t) − Σ_j v_j‖ ≤ ‖f − v_0‖ + (Σ_{i ≤ N} ‖b_i‖)/(N + 1)`, `b_i` the Bernstein coefficients of the residual and
`‖b_i‖` their `ℓ²` norms, finite sums over `T ∪ (T + S)`. -/
def ResidualBernsteinStatement : Prop :=
  ∀ (d : ℕ) (S : Finset (Fin d → ℤ)) (h : (Fin d → ℤ) → ℂ), IsHermitianHopping d S h →
    ∀ (f : LatticeL2 d) (u : ℝ → LatticeL2 d), IsFiniteRangeSolution d S h f u →
      ∀ (t : ℝ) (N : ℕ) (T : Finset (Fin d → ℤ)) (v : ℕ → (Fin d → ℤ) → ℂ), (∀ j x, x ∉ T → v j x = 0) →
        ‖u t - finiteL2 d T (fun x => ∑ j ∈ Finset.range (N + 1), v j x)‖ ≤
          ‖f - finiteL2 d T (v 0)‖ +
            (∑ i ∈ Finset.range (N + 1),
              Real.sqrt (∑ x ∈ resSupport d S T, ‖resBernstein d S h t N v i x‖ ^ 2)) / ((N : ℝ) + 1)

theorem statement_pin_ResidualBernstein : ResidualBernsteinStatement = ResidualBernsteinStatement := rfl

/-- **RES-D** Dual corrected functional: under the hypotheses of RES-G, and for a second polynomial
`Σ_{j ≤ M} s^j w_j` with coefficients vanishing outside the finite set `T'`, the functional `g = Σ_j w_j` satisfies
`|⟨g, u(t)⟩ − (⟨g, Σ_k v_k⟩ + ⟨w_0, f − v_0⟩ − Σ_{j,k} ⟨w_j, r_k⟩/(j + k + 1))| ≤ √D (‖f − v_0‖ + √(E/2))`, with `E` and
`D` the residual energies of `v` and `w`. -/
def ResidualDualStatement : Prop :=
  ∀ (d : ℕ) (S : Finset (Fin d → ℤ)) (h : (Fin d → ℤ) → ℂ), IsHermitianHopping d S h →
    ∀ (f : LatticeL2 d) (u : ℝ → LatticeL2 d), IsFiniteRangeSolution d S h f u →
      ∀ (t : ℝ) (N : ℕ) (T : Finset (Fin d → ℤ)) (v : ℕ → (Fin d → ℤ) → ℂ), (∀ j x, x ∉ T → v j x = 0) →
      ∀ (M : ℕ) (T' : Finset (Fin d → ℤ)) (w : ℕ → (Fin d → ℤ) → ℂ), (∀ j x, x ∉ T' → w j x = 0) →
        ‖(∑ x ∈ T', (starRingEnd ℂ) (∑ j ∈ Finset.range (M + 1), w j x) * u t x) -
            ((∑ x ∈ T', (starRingEnd ℂ) (∑ j ∈ Finset.range (M + 1), w j x) *
                (∑ k ∈ Finset.range (N + 1), v k x)) +
              (∑ x ∈ T', (starRingEnd ℂ) (w 0 x) * (f x - v 0 x)) -
              polyPairing d (T' ∪ resSupport d S T) M N w (resCoeff d S h t N v))‖ ≤
          Real.sqrt (resEnergy d S h t M T' w) *
            (‖f - finiteL2 d T (v 0)‖ + Real.sqrt (resEnergy d S h t N T v / 2))

theorem statement_pin_ResidualDual : ResidualDualStatement = ResidualDualStatement := rfl

end OscInt.Statements
