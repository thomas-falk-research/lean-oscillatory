## Batch RESG: global residual bounds for polynomial candidates of the finite-range lattice group (session 21, 2026-12-02)

Order. As batches CHEB, SPLIT and CONE: the statements in `OscInt/Statements/GlobalResidual.lean`, sanity theorems
with planted controls, a challenge file and a comparator, a registered numeric test before the freeze. What differs
from "statement first", said plainly: the bounds and a route on paper are in the external research packet of
2026-12-01 (mathematical-extension addendum, part B; intake `review/2026-12-02-session21-packet-answers.md`, where the
lead rederived them). The lead wrote the statements for the infinite lattice and the frozen definitions of batch FRG;
the packet states them for a finite-dimensional space.

Why. FRG-T, PROP-P, HOP-E and RES-M bound one amplitude at one site. A consumer who needs the whole state (a region
probability, an observable, the input of a next time step) needs one number for `‖u(t) − V‖` in `ℓ²`. The residual of
a candidate gives one, for any candidate, however it was produced: the bound does not ask where the candidate came
from, only what it leaves when put into the equation. A development evaluator of the quantities below exists in both
checkers (`docs/dev/residual-evaluator-spec.md`); it is not a certificate kind and these statements activate nothing.

Notation (batch FRG unchanged, plus the following). `t` real, `s ∈ [0, 1]`. A candidate is `V(s) = Σ_{j ≤ N} s^j v_j`
with every `v_j : ℤ^d → ℂ` zero outside a finite set `T`. Its residual coefficients are
`r_j = (j + 1) v_{j+1} − i t H v_j` for `j ≤ N`, with `v_{N+1} = 0`, so that `V′(s) − i t H V(s) = Σ_{j ≤ N} s^j r_j`;
each `r_j` is zero outside `T ∪ (T + S)`. `⟨a, b⟩ = Σ_x conj(a(x)) b(x)`. The residual energy is
`E = Σ_{j,k ≤ N} Re⟨r_j, r_k⟩/(j + k + 1) = ∫₀¹ ‖Σ_j σ^j r_j‖² dσ`, and the Bernstein coefficients of the residual are
`b_i = Σ_{k ≤ i} C(i,k)/C(N,k) · r_k`, `i ≤ N`. `u` is a solution of `u′ = i H u`, `u(0) = f`, `f ∈ ℓ²(ℤ^d)` arbitrary.

**RES-G (Gram form).** For a Hermitian hopping, every such `u`, real `t`, candidate and `s ∈ [0, 1]`:
`‖u(s t) − V(s)‖ ≤ ‖f − v_0‖ + √(s E)`.

**RES-B (Bernstein form, end of the cell).** Under the same hypotheses:
`‖u(t) − V(1)‖ ≤ ‖f − v_0‖ + (Σ_{i ≤ N} ‖b_i‖)/(N + 1)`.

**RES-D (dual corrected functional).** In addition let `W(s) = Σ_{j ≤ M} s^j w_j` have coefficients zero outside a
finite `T′`, residual coefficients `ρ_j` (formed from `w` as `r_j` from `v`, with `M` in place of `N`) and energy `D`,
and let `g = W(1) = Σ_j w_j`. Then
`|⟨g, u(t)⟩ − (⟨g, V(1)⟩ + ⟨w_0, f − v_0⟩ − Σ_{j ≤ M, k ≤ N} ⟨w_j, r_k⟩/(j + k + 1))| ≤ √D (‖f − v_0‖ + √(E/2))`.

What the statements say and do not say.
1. **Hermitian** is needed: the bound rests on the group being unitary. For the shift `h(1) = 1`, `h(−1) = 0` on `ℤ`,
   `f = δ_0` and the constant candidate `v_0 = δ_0` (`N = 0`): `r_0 = −i t δ_1`, `E = t²`, so RES-G at `s = 1` would give
   `‖u(t) − δ_0‖ ≤ |t|`, while `u(t, x) = (it)^x/x!` for `x ≥ 0` and `‖u(t) − δ_0‖² = I₀(2|t|) − 1`, which is about
   426.6 at `t = 4`, against `t² = 16`.
2. **The exterior counts.** `r_j` lives on `T ∪ (T + S)`, one hop outside the candidate's support. The constant
   candidate `v_0 = δ_0`, `N = 0`, for `h(±1) = 1` has `r_0 = −i t (δ_1 + δ_{−1})`, `E = 2t²`; an "interior" residual
   restricted to `T = {0}` would be `0` and would claim `u(t) = δ_0`.
3. **RES-G against RES-B.** Neither dominates. For the Taylor candidate `v_j = (it)^j H^j f/j!` (finitely supported
   `f`), `r_j = 0` for `j < N` and `r_N = −(it)^{N+1} H^{N+1} f/N!`: RES-B gives `|t|^{N+1} ‖H^{N+1} f‖/(N + 1)!`, the
   integral form of the Taylor remainder, and RES-G gives the same with `(N + 1)!` replaced by `N! √(2N + 1)`, which
   is larger for `N ≥ 1`. For a residual with cancelling Bernstein coefficients RES-G can be the smaller.
4. **Against FRG-T.** For that candidate RES-B is a bound in `ℓ²` over all sites at once, with `‖H^{N+1} f‖` in place
   of `M^{N+1} ‖f‖`; FRG-T is a bound at one site. Neither implies the other as stated.
5. **`s` scales the cell, not the candidate.** RES-G at `s` bounds `u(st) − V(s)` with the energy of the whole cell
   under the root, times `s`; it does not use the energy of `[0, s]` alone, which is smaller. RES-B is stated at
   `s = 1` only.
6. **RES-D is a statement about one functional.** `g` is the end value of the dual candidate, whatever it is; the
   corrected centre is not an entry of `V(1)`, and the radius `√D (…)` is not a bound for a vector. With `W` the
   exact adjoint solution (`ρ = 0`, `D = 0`) the corrected centre equals `⟨g, u(t)⟩` exactly.
7. **Edge cases included.** `d = 0`; `S = ∅` (then `H = 0`, `r_j = (j + 1) v_{j+1}`); `N = 0`; `M = 0`; `t = 0`
   (`u(st) = f`); `t < 0`; `T = ∅` (the zero candidate: `‖u(st)‖ ≤ ‖f‖`, true with equality by FRG-N); `f` not finitely
   supported; coefficients `v_j` listed beyond `N` are ignored. `√` of a negative number is `0` in Lean; `E` and `D`
   are nonnegative, which is part of what the proof shows and is tested in the sanity layer on data.
8. **Not stated:** several time cells with jumps; finite devices and periodic boxes; candidates that are not
   polynomials; non-Hermitian generators; a bound for the residual-optimal candidate; any statement about a program,
   a rounding, or a certificate kind. Prior art: defect-based a-posteriori error bounds and dual-weighted residuals
   are classical (`docs/prior_art.md`); nothing new is claimed for the inequalities.
