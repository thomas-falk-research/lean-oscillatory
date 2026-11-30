<!--
SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>

SPDX-License-Identifier: CC-BY-4.0
-->

# Proof route of batch CHEB (CHEB-C, CHEB-P, CHEB-N, CHEB-E, CHEB-R, CHEB-X, CHEB-M)

Written by the lead after the blind pre-proof reviews (answers `review/2026-11-30-CHEB-SPLIT-preproof-answers.md`,
stamped `stamps/20261130T161335Z-485d68e7c3d1`; a sketch of the parts, kept in the lead's scratch, predates that stamp
and was not committed before it). Every Mathlib name below is checked at the pin with its full signature in
`MathlibNames.lean` (section "Batch CHEB"); one name the lead first considered, `Complex.abs_le_abs_re_add_abs_im`,
does not exist at the pin and `Complex.norm_le_abs_re_add_abs_im` is used instead. The blueprint
`Blueprint/ChebPropagation.lean` states each part as a proposition (a part that needs another takes it as a
hypothesis, so the parts can be proved in parallel), and the lead's assembly
`OscInt/Front/ChebPropagationAssembly.lean` derives the seven statements from them; both compile, with no proof of any
part, before any part is assigned. Source of the statements: the session-20 packet's work package WP-CHEB; the
arguments below are classical (Chebyshev expansion of a polynomial; the Pell identity of the Chebyshev polynomials;
Taylor's remainder), written for this repository's definitions. The pre-proof referees found that the radii of CHEB-P,
CHEB-E and RES-M have no slack (findings B1, C1): no step below may lose a constant factor.

Notation (batches FRG, PRP, CHEB). `T_n = Polynomial.Chebyshev.T ℂ n` (integer index, `n : ℕ` cast); `c_n = chebCoeff a M n`;
`e_{N,M}(a) = chebRadius a N M`; for a hopping `h` on `S`: `c₀ = hopOnsite`, `R = chebScale` (the sum of `|Re| + |Im|`
over the offsets `z ≠ 0`), `S' = S.filter (· ≠ 0)`, `𝒮` the operator with coordinates `chebStep`
(`hopApply d S' h g / R`, `0` when `R = 0`), `T_n(𝒮) = Polynomial.aeval 𝒮 T_n`.

## 1. Plan

| Part | Proposition (`Blueprint/ChebPropagation.lean`) | Content |
|---|---|---|
| C1 | `ChebPolyFacts` | in `ℂ[X]`: `Σ_{j≤M} C((ia)^j/j!) X^j = Σ_{n≤M} C(c_n(a, M)) T_n` |
| C2 | `ChebParityFacts` | `c_n` real for even `n`, imaginary for odd `n` |
| P1 | `ChebScalarFacts` | CHEB-C ⇒ CHEB-P |
| N1 | `ChebStepOpFacts` | for Hermitian `h`: `𝒮` exists on `ℓ²` with coordinates `chebStep`, `‖𝒮‖ ≤ 1`, symmetric |
| N2 | `ChebPolyOpFacts` | an operator with coordinates `chebStep` has `(T_n(𝒮) g)(x) = chebApply n g x` |
| N3 | `ChebContractFacts` | symmetric `B` with `‖B‖ ≤ 1` ⇒ `‖T_n(B) g‖ ≤ ‖g‖` |
| E1 | `ChebPropFacts` | C1, N1, N2, N3 ⇒ CHEB-E |
| R1 | `ChebHalfFacts` | N1, N2 ⇒ CHEB-R |
| X1 | `ChebIntFacts` | CHEB-X itself |
| M1 | `ChebModFacts` | CHEB-E, CHEB-X ⇒ CHEB-M |
| A | assembly (compiled) | CHEB-C from C1 (evaluated at a real `x` by `complex_ofReal_eval_T`) and C2; CHEB-N from N1, N2, N3; the others by application |

## 2. Mathematics per part

**C1.** For `j ≥ 0`, `X^j = 2^{−j} Σ_{k=0}^{j} C(j, k) T_{j−2k}` in `ℂ[X]` with integer indices and `T_{−m} = T_m`
(`T_neg`): induction on `j` from `X · T_m = (T_{m+1} + T_{m−1})/2` (`T_mul_T` with `k = 1`, `T_one`). Grouping `k` and
`j − k` gives `X^j = Σ_{n ≤ j, j − n even} w_n 2^{−j} C(j, (j − n)/2) T_n` with `w_0 = 1`, `w_n = 2`; multiply by
`(ia)^j/j!`, sum over `j ≤ M` and exchange the two finite sums (`n ≤ j ≤ M`, `j − n` even) to obtain
`Σ_n C(c_n) T_n` with `c_n` exactly as `chebCoeff` (sum over `Finset.Icc n M`, the `if Even (j − n)` filter, `w_n` as
`if n = 0 then 1 else 2`, `C(j, (j − n)/2)`, `/2^j`). The natural subtraction `j − n` is exact on `Icc n M`
(referee A).

**C2.** Each term of `c_n` with `j − n` even has `j ≡ n (mod 2)`; `(ia)^j` is real for even `j` and purely imaginary
for odd `j` (`I^j` by `Even.neg_pow`/`pow_mul`; `a` real), and the other factors are real.

**P1.** With CHEB-C, for `|x| ≤ 1` and `y = ax`:
`e^{iy} − Σ_{n≤N} c_n T_n(x) = (e^{iy} − Σ_{j≤M} (iy)^j/j!) + Σ_{N<n≤M} c_n T_n(x)` (if `N ≥ M` the second sum is
empty and `c_n = 0` for `M < n ≤ N`, since `Icc n M` is empty). The first term is at most `|y|^{M+1}/(M+1)! ≤
|a|^{M+1}/(M+1)!` with the SHARP constant: take FRG-T (`OscInt.API.finiteRangeTaylor`) at `d = 0`, `S = {0}`,
`h(0) = 1`, datum `lp.single 2 0 1`, time `y`, applied to the curve `t ↦ e^{it} • δ_0`, proved a solution directly
in the part (revised after the route referee, finding CH-4: FRG-T holds for every solution, so neither FRG-E nor the
explicit solution `expSol`, which is in the PRP sanity layer `OscInt/Front/FiniteRangePropagationSanity.lean`, not the
FRG one as this sentence first said, is needed), so FRG-T gives `|e^{iy} − Σ_{j≤M} (iy)^j/j!| ≤ |y|^{M+1}/(M+1)!` (mass 1); `|y| ≤ |a|` from
`|x| ≤ 1`. Mathlib's `Complex.exp_bound` loses the constant and may not be used. The second term: `|T_n(x)| ≤ 1`
(`abs_eval_T_real_le_one`) and `‖c_n‖ ≤ |Re c_n| + |Im c_n|` (`Complex.norm_le_abs_re_add_abs_im`).

**N1.** Let `A'` be the operator of F-op (`opFacts`) for `S'`, with `‖A'‖ ≤ hopMass d S' h = Σ_{z ∈ S'} ‖h z‖ ≤ R`
(`Complex.norm_le_abs_re_add_abs_im` termwise), and `𝒮 = (R⁻¹ : ℂ) • A'`: coordinates `R⁻¹ · hopApply d S' h g x =
chebStep` (division is multiplication by the inverse; `R⁻¹ = 0` when `R = 0`, as Lean's `x / 0 = 0`), norm at most
`R⁻¹ R ≤ 1` (or `0`). Symmetric: `h` is Hermitian on `S'` (`−z ≠ 0` when `z ≠ 0`), so F-sym (`symmFacts`) gives it
for `A'`, and `R⁻¹` is real (`inner_smul_left`, `inner_smul_right`, `Complex.conj_ofReal`).

**N2.** Induction on `n` with `T_0 = 1`, `T_1 = X`, `T_{n+2} = 2X T_{n+1} − T_n` (`T_zero`, `T_one`, `T_add_two` at
`n : ℤ` cast from `ℕ`); `aeval` is an algebra homomorphism (`Polynomial.aeval_X`, `aeval_mul`, `aeval_C`), and the
coordinate formula of `B` turns `2 B (T_{n+1}(B) g)` into `2 · chebStep (chebApply (n+1) g)`; the coordinates of `g`
pass through `lp` subtraction and scalar multiplication pointwise. `chebApply` is defined by the same three cases.

**N3.** The Pell identity in `ℂ[X]`: `T_n² + (1 − X²) U_{n−1}² = 1` for `n ≥ 1` (and `T_0 = 1`), proved by induction
from `T_add_two`, `U_add_two`, `U_zero`, `U_neg_one` (or from `T_eq_X_mul_T_sub_pol_U`,
`one_sub_X_sq_mul_U_eq_pol_in_T`); the lead's check of this identity is part of the route referee's task. Then for
`P = T_n(B)`, `Q = U_{n−1}(B)`: `P` and `Q` are symmetric (polynomials with integer coefficients in a symmetric `B`:
`aeval` of `map (Int.castRingHom ℂ)` of `T ℤ n`, `map_T`; induction on the polynomial or on `n`), commute with `B`, and
`‖g‖² = re⟪g, P² g + (1 − B²) Q² g⟫ = ‖P g‖² + ‖Q g‖² − ‖B Q g‖² ≥ ‖P g‖²` because `‖B v‖ ≤ ‖B‖ ‖v‖ ≤ ‖v‖`
(`ContinuousLinearMap.le_opNorm`). An alternative with Mathlib's continuous functional calculus (the spectrum of a
symmetric `B` with `‖B‖ ≤ 1` lies in `[−1, 1]`, and `‖p(B)‖ ≤ sup_{[−1,1]} |p|`) is allowed if its names check at the
pin; the Pell route is elementary and preferred.

**E1.** For a Hermitian `h` and a solution `u` with datum `f`: `h(0)` is real when `0 ∈ S`, so
`hopApply d S h g = c₀ g + hopApply d S' h g`, and `v(t) = e^{−itc₀} u(t)` is a solution for `S'` with datum `f`
(product rule for `HasDerivAt`; the derivative of `e^{−itc₀}`). FRG-T for `S'` (`taylorFacts` with the operator `A'`
of F-op for `S'`, whose norm is at most `hopMass d S' h`, and F-norm `normFacts` for the Hermitian `h` on `S'`; revised
after the route referee, finding CH-1: N1 exports only some `B`, so E1 proves `A' = (R : ℂ) • B` from the coordinates,
with `h = 0` on `S'` when `R = 0`) gives `‖v(t) − Σ_{j≤M} (it)^j/j! A'^j f‖ ≤ (|t| ·
hopMass d S' h)^{M+1}/(M+1)! ‖f‖ ≤ |tR|^{M+1}/(M+1)! ‖f‖`. With `A' = R 𝒮` (both sides are `0` when `R = 0`),
`Σ_{j≤M} (it)^j/j! A'^j = aeval 𝒮 (Σ_{j≤M} C((itR)^j/j!) X^j) = Σ_{n≤M} c_n(tR, M) T_n(𝒮)` by C1 at `a = tR`.
Split `Σ_{n≤M} = Σ_{n≤N} + Σ_{N<n≤M}` (`c_n = 0` beyond `M`); the tail has norm at most
`Σ_{N<n≤M} (|Re c_n| + |Im c_n|) ‖T_n(𝒮) f‖ ≤ (e_{N,M}(tR) − |tR|^{M+1}/(M+1)!) ‖f‖` by N3. Hence
`‖v(t) − Σ_{n≤N} c_n T_n(𝒮) f‖ ≤ e_{N,M}(tR) ‖f‖`; take `w = e^{itc₀} Σ_{n≤N} c_n T_n(𝒮) f` (coordinates by N2:
`e^{itc₀} chebPoly d S h t N M f x`) and multiply by the unit `e^{itc₀}` (`Complex.norm_exp_ofReal_mul_I`). The gauge
sign `e^{+itc₀}` is the right one (referees A and B refuted the opposite sign numerically).

**R1.** `T_{2m} = 2T_m² − 1` and `T_{2m+1} = 2T_m T_{m+1} − X` (`T_mul_T` with `k = m` and `k = m + 1`, `T_zero`,
`T_neg`, `T_one`). For `𝒮` of N1 and `δ_y = lp.single 2 y 1`: `(T_{2m}(𝒮) δ_y)(x) = 2⟪δ_x, T_m(𝒮) T_m(𝒮) δ_y⟫ −
δ_y(x) = 2⟪T_m(𝒮) δ_x, T_m(𝒮) δ_y⟫ − δ_y(x)` (`lp.inner_single_left`; `T_m(𝒮)` symmetric, proved inside R1 as N3 proves it internally, since no proposition
supplies it: route referee, finding CH-2) `= 2 Σ'_s
conj((T_m δ_x)(s)) (T_m δ_y)(s) − δ_y(x)` (`lp.inner_eq_tsum`), and the support of `chebApply m δ_x` lies in
`hopReach d S' x m` (induction on `m` with the three cases of `chebApply`, as P-supp; a new lemma of this part), so the
sum is the finite one (`tsum_eq_sum`). The odd case alike, with `chebStep d S h δ_y x` for `(X δ_y)(x)`. Coordinates
by N2.

**X1.** No Hermitian hypothesis. With `h = c/D`, `D > 0`, `R' = gaussChebScale > 0`: `R = R'/D`, and
`chebStep g x = (1/R') Σ_{z ∈ S'} c(z) g(x − z)`; induction on `n` (the three cases of `chebApply` and `gaussCheb`):
`chebApply n δ_y x = B_n(x)/R'^n`, using `toComplex` of sums and products (`map_sum`, `map_mul`) and
`(R')^{n+2} = R'^2 R'^n`. As P-walk.

**M1.** FRG-E gives existence and uniqueness. For a solution `u` with datum `δ_y` and `t = a/b`, CHEB-E with `f = δ_y`
(norm 1, P-delta) gives `w` with `‖u(t) − w‖ ≤ e_{N,M}(tR)`; at the site `x`, `|u(t, x) − w(x)| ≤ ‖u(t) − w‖`
(`lp.norm_apply_le_norm`). With `R = R'/D`, `tR = α`; `w(x) = e^{itc₀} Σ_{n≤N} c_n(α, M) chebApply n δ_y x`, and by
CHEB-X (when `R' > 0`) `chebApply n δ_y x = B_n(x)/R'^n`, so `|w(x)| = |P|`. When `R' = 0` (referee B, finding B2):
`α = 0`, `c_n(0, M) = 0` for `n ≥ 1` and `c_0 = 1`, so both `Σ` reduce to the term `n = 0`, where
`chebApply 0 δ_y x = δ_y(x) = B_0(x)/R'^0` by definition; CHEB-X is not used there. Then `|P| − e ≤ |u(t, x)| ≤ |P| + e`,
`|u(t, x)| ≤ ‖u(t)‖ = 1` (FRG-N), and the squared clauses follow from the modulus clauses (`0 ≤ max(0, |P| − e)`).

**Assembly (compiled before any part).** `chebCoeff_of` (C1 evaluated at `x`, `complex_ofReal_eval_T`; C2),
`chebScalar_of`, `chebContraction_of` (N1, N2, N3), `chebPropagation_of`, `chebHalfDepth_of`, `chebRecurrence_of`,
`hopChebModulus_of`.

## 3. As compiled (added after the post-proof reviews)

The compiled parts follow this route with these differences of technique, none of mathematics (post-proof findings
A-F4, B-PP-2): C1 expands `(2X)^j` with `T_add_one` (the case `k = 1` of `T_mul_T`) and exchanges the sums with
`Finset.sum_fiberwise_of_maps_to` and `Finset.sum_comm'`; N3 also uses `U_eq_X_mul_U_add_T` and `map_U`; R1 proves the
symmetry of `T_m(𝒮)` by a two-step induction with commutation, not by N3's argument; E1 takes F-norm from
`OscInt.API.finiteRangeNorm` on `S'`. The names the compiled files use are checked by Lean; `MathlibNames.lean` lists
the names this route cites.

## 4. Risks

- N3's symmetry of `T_n(𝒮)`: if the Pell route meets an API gap, the continuous functional calculus is the fallback;
  the agent reports which it used.
- E1's gauge: the decomposition `hopApply d S h = c₀ + hopApply d S' h` needs `h(0)` real, which `IsHermitianHopping`
  gives only when `0 ∈ S`; when `0 ∉ S`, `c₀ = 0` and the decomposition is trivial.
- P1's use of FRG-T at `d = 0`: the type `Fin 0 → ℤ` has one element; the solution is proved directly in the part
  (finding CH-4).
