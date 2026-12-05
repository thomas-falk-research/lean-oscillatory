<!--
SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>

SPDX-License-Identifier: CC-BY-4.0
-->

# Implementation-intake finding of 2026-12-05 (session 23): evolution convention of research revision 5

Written by the lead, in the lead's words, under the owner decision
`docs/decisions/2026-12-05-session23-reconciliation-authorisation.md` (point 2). The research packet stays outside the
repository and unchanged; this record cites it only by its content (rule 19). Exact controls:
`experiments/convention/convention_controls.py` (standard library only).

## Finding

Research revision 5 writes the dynamics in the physical convention `i ψ′ = H_phys ψ`. On a normalised cell
`x ∈ [0, 1]` of physical length `t h_j`, its generator is `A_j = −i t h_j H_j`. The repository's frozen statements use
`u′ = i H u`. Severity MAJOR for any future statement built from the packet, and none for the packet's own exploratory
evidence. A formula moved across without the translation below gives the time-reversed dynamics, or the
complex-conjugate amplitude. Its squared modulus is unchanged, so a probability-only check does not see the error (the
SIM clarifications of 2026-12-04 in `docs/statements.md` record the same blind spot).

## The pinned definitions (read at f13cf78)

- `IsFiniteRangeSolution` (`OscInt/Statements/FiniteRange.lean`): `u 0 = f`, and the derivative in `ℓ²` at every real
  time is `i (H u(t))` at every site, with `hopApply`: `(H g)(x) = Σ_{z ∈ S} h(z) g(x − z)`. The module docstring says
  the physical equation `i ψ′ = H_phys ψ` is the case `H = −H_phys`. Time is signed and real.
- `IsHermitianHopping` (the same module): `S = −S` and `h(−z) = conj h(z)`.
- In `OscInt/Statements/FiniteRangePropagation.lean`: `hopTaylor`, `Σ_{k ≤ N} (i t)^k / k! · H^k g`; `hopRadius`,
  `(|t| M)^{N+1} / (N+1)!` with `M` the hopping mass; and `gaussWalk`, `gaussTaylorNum`:
  `A_k = (b D k) A_{k−1} + (i a)^k W_k`, for `t = a/b` and `h = c/D`. `gaussMass`: `Σ (|Re c| + |Im c|)/D`.
- The inner product `inner ℂ` of Mathlib is conjugate-linear in its first argument and linear in its second, the same
  as the packet's. Evidence at the pin: `OscInt/Front/SplitTaylorMoment.lean` rewrites `⟪g, I • x⟫` with
  `inner_smul_right` (line 146), in a module that the replay of eb0fb79 checked. There is no inner product in any
  frozen statement of the HOP-E line; it enters only through the drafts (RES-G, PCW) and future statements.

## Translation

Choose one of the two rules and apply it once:
- **(a) generator:** `H = −H_phys`, that is `h = −h_phys` and `c = −c_phys`, with `t` unchanged;
- **(b) time:** keep `H_phys` and evaluate the repository's solution at `−t`.

Applying both is the identity map, and it is wrong (control T2). The table uses rule (a).

| Object | Research revision 5 | Repository | Note |
|---|---|---|---|
| Generator on a cell | `A_j = −i t h_j H_phys` | `A_j = i t h_j H` | equal objects (T5) |
| Primal Taylor terms | `(−i t)^k / k! · H_phys^k f` | `(i t)^k / k! · H^k f` | equal coefficients (T1) |
| Gaussian numerators | `c_phys`, `a` | `c = −c_phys`, `a`; equivalently `c_phys`, `−a` | `A_N` equal (T3); `P = A_N/((bD)^N N!)` equals the research Taylor value |
| Mass, radius | `M`, `(\|t\| M)^{N+1}/(N+1)!` | unchanged | `\|−h\| = \|h\|`; `gaussMass` invariant (T3) |
| Residual | `r = p′ − A p` | the same `r` | same object once `A` is translated (T5); with `H = +H_phys` it is wrong |
| Adjoint | `A* = i t h_j H_phys` | `A* = −i t h_j H = −A` | skew-adjoint for real `t`, `h_j` (T5) |
| Dual residual | `d = z′ + A* z` | `d = z′ − i t h_j H z` | identity `⟨z, e⟩′ = ⟨d, e⟩ − ⟨z, r⟩` checked exactly; `A` in place of `A*` fails (T5) |
| Exact dual | `z′ = −A* z` | `z′ = i t h_j H z`, the primal equation, run backward from `g` | follows from skew-adjointness |
| Jumps | `e⁺ = e⁻ + J`, `J = p⁻ − p⁺`; increment `⟨z⁺, J⟩ + ⟨z⁺ − z⁻, e⁻⟩` | unchanged | convention-free (T6) |
| Amplitude goal | `⟨g, u(T)⟩`, conjugate-linear in `g` | `u(t, x) = ⟨δ_x, u(t)⟩` | the other linearity gives `conj u(t, x)` (T4) |
| Quadratic observable | centre `2 Re C − b`, radius `2ρ + M_O E²`, for any Hermitian `O` (names below) | unchanged | `O` is not translated (T7, T9, T10) |
| Energy | `⟨ψ, H_phys ψ⟩` | `−⟨u, H u⟩` | the one observable that changes sign (T7) |
| Parameter family | `H_phys(λ) = H₀ + λ K` | `H(λ) = −H₀ − λ K` | negate the direction `K` too (T8); PROP-U's `M_{h−g}` is invariant |
| Signed time, `t = 0` | `t` real, any sign | the same `t` under rule (a) | `t = 0` is the identity in both |

Names in the quadratic row, as the packet defines them: `p` is the candidate at the final time, `g = O p`,
`b = ⟨p, O p⟩` (real), `e = u − p`; `C` and `ρ` are a computed value and radius with `|C − ⟨g, u⟩| ≤ ρ`;
`E ≥ ‖e‖`; `M_O ≥ ‖O‖`. The exact identity is `⟨u, O u⟩ = 2 Re ⟨g, u⟩ − b + ⟨e, O e⟩`. The packet also intersects
with `b ± M_O E (2‖p‖ + E)`. `M_O` is a bound of the observable, not the hopping mass `M` of the row above it.

Example: SIM-ENTRY-2 is the chain with `h(±1) = 1`, so `h_phys(±1) = −1`, the usual tight-binding sign. Its centre
`i/10` at `t = 1/10`, site `+1`, `N = 2` comes out of the pinned recurrence and out of the research convention's goal
`⟨δ₁, u⟩` (T4). The chain with `h_phys(±1) = +1` gives `−i/10` and violates the imaginary-part clause.

## Controls

`python3 -I -B experiments/convention/convention_controls.py` gives exit 0, empty stderr and identical bytes (SHA-256
7f20ede2ac4503784c6fe6cde6134dde05b35b3753c90f777ec428466bf654df). It was run with and without `-O` under CPython
3.11, 3.12 and 3.13 at 2026-12-05T14:36:15Z, on script SHA-256
f58f27f0a929796e00abd5fff8ef72c221c365e2e19258877a346d0ae1b9f457. Earlier versions of the script, with fewer checks, are
in the session log (rows 14:10:38 and 14:21:53, and the row of the fresh-context check that asked for the extension).
- **Result.** 28 identities and preconditions hold, and 14 planted wrong translations fail, each by an exact
  computation. Hermitian preconditions are checks, not assertions, so `-O` does not remove them.
- **Which checks see the convention.** Each check is labelled in the output: 22 are convention-sensitive (they involve
  the sign or the linearity of the translation) and 20 are convention-free (identities the translation leaves alone,
  such as the jump increment, the dual identity, the quadratic identity and its radius). A mutation run, outside the
  repository, that replaces the translation `H = −H_phys` by `H = +H_phys` in the script makes 7 checks fail: T1, T2's
  plant (which then holds), the T5 generator and residual, the T5 residual plant, the T7 energy and the T9 expectation.
  The T8 checks build both parameter families explicitly, so they test the rule for the direction `K` on their own.
- **New in this version.** T9 compares the expectation `⟨u_N(t), O u_N(t)⟩` of a generic Hermitian `O` along the
  degree-`N` Taylor polynomials of both conventions, with a plant `H = +H_phys`. It also shows the blind spot: the norm
  of `u_N(t)` is exactly the same under the wrong sign. T8 adds the derivative in `λ`: the generator's derivative is
  `−i K` in both conventions, and the derivative of every Taylor coefficient agrees; a direction left unnegated fails.
  T5 adds the residual computed from each convention's own generator. T10 checks the packet's radius exactly:
  `|⟨e, O e⟩|² ≤ Σ|O_ij|² ‖e‖⁴`; the radius `2ρ + M_O E²` with rational outward bounds (`M_O` the Frobenius norm,
  rounded up) and `C` at the extreme of its enclosure; the plant `ρ + M_O E²` fails; and the second enclosure holds.
- **Data.** A 4×4 complex Hermitian `H_phys` with complex off-diagonal entries and distinct nonzero diagonal entries;
  a complex datum that is not normalised; the signed time `t = −3/7`; degree 7.
- **Lattice cases.**
  - A stencil `{−1, 0, +1}` with complex hopping `(2 ± 3i)/7` and an on-site term `5/7`, at `t = −2/5`, degree 5.
    It is checked against a dense window wider than the light cone.
  - The SIM chain.
- **Planted errors that must fail:**
  - the sign not flipped;
  - both flips together;
  - the transpose used in place of the negation;
  - `c = +c_phys`;
  - the other linearity of the inner product;
  - the hopping sign not flipped on the chain;
  - `A` used in place of `A*` in the dual;
  - the residual formed with `+H_phys`;
  - the jump sign reversed;
  - the quadratic centre without the factor 2;
  - the parameter direction not negated, in the family and in its derivative;
  - the expectation of `O` with `H = +H_phys`;
  - the quadratic radius `ρ + M_O E²`.

Scope: these are exact checks of algebraic identities on finite data, at level L1 of the verification ladder; they are
not a Lean proof. They check the translation, not the packet's bounds. The packet's own scripts were replayed
separately (session log, row 13:42:11).

ASSUMED(L3, the translation enters a frozen statement only through a reviewed statement, lead and referees): any future
statement that imports a packet formula must state its convention, and its sanity layer must include one complex,
signed-time bite that distinguishes `u` from `conj u`. Controls T1 and T4 are templates for that bite.
