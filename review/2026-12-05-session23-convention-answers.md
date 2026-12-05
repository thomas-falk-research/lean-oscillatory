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
- `IsHermitianHopping`: `S = −S` and `h(−z) = conj h(z)`.
- `hopTaylor`: `Σ_{k ≤ N} (i t)^k / k! · H^k g`. `hopRadius`: `(|t| M)^{N+1} / (N+1)!`.
- `gaussWalk`, `gaussTaylorNum` (`OscInt/Statements/FiniteRangePropagation.lean`):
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
| Quadratic observable | centre `2 Re C − b`, radius `2ρ + M E²`, for any Hermitian `O` | unchanged | `O` is not translated (T7) |
| Energy | `⟨ψ, H_phys ψ⟩` | `−⟨u, H u⟩` | the one observable that changes sign (T7) |
| Parameter family | `H_phys(λ) = H₀ + λ K` | `H(λ) = −H₀ − λ K` | negate the direction `K` too (T8); PROP-U's `M_{h−g}` is invariant |
| Signed time, `t = 0` | `t` real, any sign | the same `t` under rule (a) | `t = 0` is the identity in both |

Example: SIM-ENTRY-2 is the chain with `h(±1) = 1`, so `h_phys(±1) = −1`, the usual tight-binding sign. Its centre
`i/10` at `t = 1/10`, site `+1`, `N = 2` comes out of the pinned recurrence and out of the research convention's goal
`⟨δ₁, u⟩` (T4). The chain with `h_phys(±1) = +1` gives `−i/10` and violates the imaginary-part clause.

## Controls

`python3 -I -B experiments/convention/convention_controls.py` gives exit 0, empty stderr and identical bytes (SHA-256
5c05f5c6df36b261db110790b398416046d9e2d07e37e146d0b4d6642fc30fa9). It was run with and without `-O` under CPython 3.11,
3.12 and 3.13 at 2026-12-05T14:21:53Z, on script SHA-256 7cb42127c97115b139b00a96329158341030608f09d74404657e54f887576564 (an earlier run at 14:10Z, on the same script before its docstring named this record, gave the same output).
- **Result.** 15 identities hold, and 11 planted wrong translations fail, each by an exact computation.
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
  - the parameter direction not negated.

Scope: these are exact checks of algebraic identities on finite data, at level L1 of the verification ladder; they are
not a Lean proof. They check the translation, not the packet's bounds. The packet's own scripts were replayed
separately (session log, row 13:42:11).

ASSUMED(L3, the translation enters a frozen statement only through a reviewed statement, lead and referees): any future
statement that imports a packet formula must state its convention, and its sanity layer must include one complex,
signed-time bite that distinguishes `u` from `conj u`. Controls T1 and T4 are templates for that bite.
