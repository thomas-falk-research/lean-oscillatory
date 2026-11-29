<!--
SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>

SPDX-License-Identifier: CC-BY-4.0
-->

# Batch FRG: the proof route (session 18, 2026-11-29)

Written by the lead after the stamp of the pre-proof answers (`stamps/20261129T031608Z-b821660f557a`,
`review/2026-11-29-FRG-preproof-answers.md`). Statements: `OscInt/Statements/FiniteRange.lean`; blueprint
`Blueprint/FiniteRange.lean` (one proposition per part); the lead's assembly `OscInt/Front/FiniteRangeAssembly.lean`
(compiled before any part, against `import OscInt` and `import Blueprint`):
`frgE_of (F-op) (F-exp) (F-unique)`, `frgN_of (F-op) (F-sym) (F-norm)`, `frgT_of (F-op) (F-sym) (F-norm) (F-pow)
(F-taylor)`, `frgK_of (F-op) (F-exp) (F-unique) (F-conv)`. Every Mathlib name below was `#check`ed at the pin on
2026-11-29 (session scratch; the names a part actually uses go into `MathlibNames.lean` when it is integrated).
The classical mathematics: bounded generators and their exponentials, Taylor remainders, Fourier series on the torus;
no novelty is claimed (`docs/statements.md`, "Batch FRG").

Conventions at the pin: `OscInt.LatticeGroupAux.shiftVector d z g` has coordinates `g (x + z)` (`shiftVector_apply`)
and norm `‖g‖` (`shiftVector_norm`), so `hopApply`'s term `g(x − z)` is `shiftVector d (−z) g`. The batch-LS parts are
the model: `OscInt/Front/LatticeGroupOp.lean`, `…Exp.lean`, `…Unique.lean`, `…Stencil.lean`, `…FourierStencil.lean`,
`…Series.lean`, `…Conv.lean`.

| Part | Statement (`Blueprint/FiniteRange.lean`) | Route | Names |
|---|---|---|---|
| F-op | `OpFacts` | `A = Σ_{z∈S} h(z) • shift(−z)` as a sum of continuous linear maps (`OscInt.LatticeGroupAux.shiftLinear` gives the linear map; bound each term by `‖h z‖`, `shiftVector_norm`); coordinate formula by `lp.coeFn_sum`, `lp.coeFn_smul`; `‖A‖ ≤ Σ ‖h z‖` by `norm_sum_le` and `ContinuousLinearMap.opNorm_le_bound` | `ContinuousLinearMap.opNorm_le_bound`, `lp.coeFn_sum`, `lp.coeFn_smul` |
| F-exp | `ExpSolutionFacts` | as batch LS's `expSolutionFacts`: `OscInt.LatticeGroupAux.expOrbit_hasDerivAt` is generic in the operator; the coordinate clause from `IsHopOp` | `hasDerivAt_exp_smul_const'`, `NormedSpace.exp_zero` |
| F-unique | `UniqueFacts` | as LS's `uniqueFacts`: the derivative of a solution equals `(I • A)(u t)` as an `lp` vector (`lp.ext`), then `ODE_solution_unique_univ` with the Lipschitz field `(I • A).restrictScalars ℝ` | `ODE_solution_unique_univ`, `ContinuousLinearMap.lipschitzWith` |
| F-sym | `SymmFacts` | `⟨A g, g'⟩ = Σ_x conj((A g)(x)) g'(x)` (`lp.inner_eq_tsum`; the inner product is conjugate-linear in the first slot); insert the finite sum over S, exchange it with the sum over x (finite sum of summable families), substitute `x ↦ x + z` in the term of z (`Equiv.addRight`, `tsum` reindexing), and use `−z ∈ S`, `conj h(z) = h(−z)` to reindex the finite sum by `z ↦ −z` (`Finset.sum_nbij'` or `Finset.sum_neg_index`-type reindexing on a set closed under negation) | `lp.inner_eq_tsum`, `Equiv.tsum_eq`, `Summable.tsum_finsetSum`-type exchange (`tsum_sum`) |
| F-norm | `NormFacts` | the derivative of `‖u t‖²` is `2 Re⟨u t, i A (u t)⟩ = 0` (symmetry makes `⟨g, A g⟩` real); `HasDerivAt.inner`, then `is_const_of_deriv_eq_zero`; the derivative of `u` is `(I • A)(u t)` as in F-unique | `HasDerivAt.inner`, `is_const_of_deriv_eq_zero`, `inner_self_eq_norm_sq_to_K` |
| F-pow | `PowFacts` | induction on k: `(A^(k+1)) g = A ((A^k) g)` (`pow_succ'`, `ContinuousLinearMap.mul_apply`), `IsHopOp`, and `Function.iterate_succ_apply'`; the coordinate functions agree because `hopApply` only reads coordinates | `Function.iterate_succ_apply'`, `pow_succ'` |
| F-taylor | `TaylorFacts` | `R_N(t) = u(t) − Σ_{k≤N} (it)^k/k! A^k f`. For t ≥ 0, induction on N: `R_N′(t) = iA R_{N−1}(t)` with `R_{−1} = u`, ‖u(s)‖ = ‖f‖ by hypothesis; `image_norm_le_of_norm_deriv_right_le_deriv_boundary` with the boundary `B(s) = (s M)^{N+1}/(N+1)! ‖f‖`, `B′ = M · (s M)^N/N! ‖f‖ ≥ ‖iA R_{N−1}(s)‖`. For t < 0, the reflected curve `s ↦ u(−s)` solves the equation of `−h` (Hermitian, same mass), and `(i(−t))^k A^k = (it)^k (−A)^k`; alternatively run the comparison on `[t, 0]` with `‖·‖` of the reflected function. The derivative of u is `(I • A)(u t)` as in F-unique. No `e^{\|t\|M}` factor: unitarity enters through `‖u(s)‖ = ‖f‖` at the base step only | `image_norm_le_of_norm_deriv_right_le_deriv_boundary`, `HasDerivAt.sum`, `hasDerivAt_pow` |
| F-conv | `KernelConvFacts` | as batch LS (`…Stencil`, `…FourierStencil`, `…Series`, `…Conv`), with the stencil `c_k = H^k δ₀` (finite support, `Σ_z \|c_k(z)\| ≤ M^k`), `A^k f (x) = Σ_y c_k(x − y) f(y)`; `c_k(n) = (2π)^{−d} ∫_{[−π,π]^d} P(k)^k e^{i n·k} dk` by orthogonality of `e^{i m·k}` on the box (`∫ = (2π)^d δ_{m0}` for `m ∈ ℤ^d`) and the finite expansion of `P^k`; `G(t, n) = Σ_k (it)^k/k! c_k(n)` by `MeasureTheory.integral_tsum` with `\|P\| ≤ M` on the box; `exp(t•iA) f x = Σ_k (it)^k/k! (A^k f)(x)` by `NormedSpace.exp_eq_tsum` and continuity of evaluation; then exchange the two sums (absolutely convergent: `Σ_k Σ_y (\|t\|M)^k/k! … `), as LS's `kernelConvFacts`. Hermitian is not needed (FRG-K's hypothesis is unused, finding K-b) | `NormedSpace.exp_eq_tsum`, `MeasureTheory.integral_tsum`, `tsum_comm'`-type exchange |

Order and risk. F-op, F-exp, F-unique and F-pow are generalisations of proved LS parts (low risk). F-sym and F-norm
are short but need the `lp` inner-product bookkeeping (medium). F-taylor is the new analytic part (medium; the
comparison theorem's right-derivative form is the known friction point). F-conv is the longest (the LS Fourier parts
generalised from the cosine symbol to a finite exponential sum; high effort, low mathematical risk). The batch can be
accepted in two steps: FRG-E, FRG-N and FRG-T need neither F-conv nor any Fourier analysis.

## Revision after the route referee (2026-11-29; `review/2026-11-29-FRG-route-answers.md`)

- Correction of the opening sentence: two names in the table, `tsum_sum` and `tsum_comm'`, do not exist at the pin
  (finding m5); the parts use `Summable.tsum_finsetSum` and `Summable.tsum_comm`. The names actually used by the
  parts are in `MathlibNames.lean` (section "Batch FRG"), compiled by `make lean`.
- F-op comes first; the shared lemma "a solution's derivative is `(I • A)(u t)`" is
  `OscInt.FiniteRangeAux.solution_hasDerivAt` (`OscInt/Front/FiniteRangeDeriv.lean`); F-taylor has its own copy
  `TaylorAux.sol_deriv` (m1).
- F-sym as built: `A g = Σ_{z∈S} h(z) • shift(−z) g`, `⟨shift(−z) g, g'⟩ = ⟨g, shift(z) g'⟩` by `lp.inner_eq_tsum` and
  `Equiv.addRight`, then the finite sum reindexed by `z ↦ −z` (`Finset.sum_nbij'`); no exchange of infinite sums.
- F-taylor as built: induction on N from `T_0 = 0` for t ≥ 0 with the unprimed comparison theorem on `[0, t]`; for
  t < 0 the reflected curve `s ↦ u(−s)`, whose derivative is `(I • (−A))` of it and whose norm is `‖f‖` by u's
  conservation; the Taylor sums agree term by term (`Even.neg_pow`, `Odd.neg_pow`) (m2).
- F-conv as built: the stencil `c_k = (hopApply)^[k] δ₀`, `‖c_k‖₁ ≤ M^k`, `A^k f = c_k * f`; the Fourier formula by the
  eigenvalue recursion `hopApply (character · k) = P(k) · character` and batch LS's `coefficient_zero` (m3); the
  kernel series by dominated convergence with the bound `(|t|M)^n/n!`; the convolution as LS's `kernelConv_of` with
  `4d` replaced by M, reusing LS's generic lemmas.
