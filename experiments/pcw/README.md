<!--
SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>

SPDX-License-Identifier: CC-BY-4.0
-->
# PCW: positive-comparison witnesses for verified linear and fixed-point computation (design note)

**Status: development only; no statement here is frozen, stamped, refereed or formalised** (the files appear in
the whole-tree manifests of later stamps, as every tracked file does; that freezes nothing). The statements below are
*proposals* for a later statement batch "PCW". Their proofs are on paper, written and self-checked by the author of
this note (an AI agent, 2026-12-04); no independent referee has read them, so the label is PROVEN (unrefereed), i.e.
"proof written, every step checked by the writer, not independently refereed". No Lean was written or run for this
note (repository rule: no proof of a statement before its freeze and blind review, `docs/lessons.md`, rules 1-3).
All mathematics here is **classical** (nonnegative matrices, M-matrices, componentwise error bounds, adjoint
correction); no novelty is claimed. The input was an external research packet ("S22", PCW lane: research/01,
research/06, implementation/06, fixtures/pcw-repair.json, reference/pcw_repair.py), treated as untrusted data: the
author of this note read its code and did not run it (the lead ran the packet's `reference/recheck_fixtures.py` at
intake); every number it reports was recomputed here by independent code.

| File | What it is |
|---|---|
| `pcw.py` | Exact checker (Fractions, sparse dict rows): `check_comparison` (L1), `repair` (L2), `goal_correction` and `goal_correction_gaussian` (L3), `spectral_radius_below_one` (L4(c)), `solve` (exact elimination oracle) |
| `chains.py` | The packet's five anisotropic chain examples: parameters taken from the packet's reference code (read, not run), arithmetic re-implemented and checked against independent exact elimination |
| `test_pcw.py` | 21 unittest cases: packet fixtures, controls, n = 0, seeded random systems, one counterexample per dropped hypothesis, validation |
| `measure.py` | Bit lengths and wall time of witnesses against a direct exact solve, n up to 512 |

Run from this directory: `python3 -m unittest -v test_pcw` (about 1.5 s) and `python3 measure.py` (about 55 s;
dominated by the dense exact elimination at n = 512). Seed of every random test and of the measurement: `20261204`.

## Notation

`n ≥ 0` is finite; vectors are in `ℝⁿ` (the checker uses `ℚⁿ`); `≤`, `<`, `|·|` and `(·)₊ = max(·, 0)` act
componentwise; `B ≥ 0` means every entry is `≥ 0`; `uᵀv = Σᵢ uᵢvᵢ`. For `n = 0` every vector is empty, every
inequality between vectors is true and every sum is `0`. A **strict weight** for a square `B ≥ 0` is a vector
`a ≥ 0` with `a − Ba > 0`; then `a > Ba ≥ 0`, so `a > 0`, and `θ := maxᵢ (Ba)ᵢ/aᵢ < 1` (for `n = 0`, `θ := 0`).
`‖x‖_a := maxᵢ |xᵢ|/aᵢ` is a norm on `ℝⁿ` for `a > 0`.

**Fact W** (used in L4). If `B ≥ 0` and `a > 0` with `Ba ≤ θa`, then `|Bx| ≤ B|x|` and `‖Bx‖_a ≤ θ‖x‖_a` for all
`x`. *Proof.* `|(Bx)ᵢ| ≤ Σⱼ Bᵢⱼ|xⱼ| = (B|x|)ᵢ` by the triangle inequality and `Bᵢⱼ ≥ 0`; and `|xⱼ| ≤ ‖x‖_a aⱼ`, so
`(B|x|)ᵢ ≤ ‖x‖_a (Ba)ᵢ ≤ θ‖x‖_a aᵢ`; divide by `aᵢ > 0` and take the maximum over `i`. ∎

## L1. Finite dual conditional comparison

**Identity.** For any real square `B` and any vectors `e, r, c, y` of length `n`:

    yᵀr − cᵀe = yᵀ(r + Be − e) + (y − Bᵀy − c)ᵀe.                                      (★)

*Proof.* Expand: `yᵀr + yᵀBe − yᵀe + yᵀe − (Bᵀy)ᵀe − cᵀe`; `yᵀBe = (Bᵀy)ᵀe` (both are `Σᵢⱼ yᵢBᵢⱼeⱼ`); the
middle terms cancel. ∎

**L1a (PROVEN, unrefereed).** Let `B` be any real `n×n` matrix (no sign condition), `r, c` arbitrary, and
`e, y ∈ ℝⁿ` with **`e ≥ 0`**, **`y ≥ 0`**, `e ≤ r + Be` and `c + Bᵀy ≤ y`. Then `cᵀe ≤ yᵀr`.
*Proof.* In (★), the first term is a sum of products of `yᵢ ≥ 0` and `(r + Be − e)ᵢ ≥ 0`; the second of
`(y − Bᵀy − c)ᵢ ≥ 0` and `eᵢ ≥ 0`. Both are `≥ 0`. ∎

**L1b (PROVEN, unrefereed).** Let **`B ≥ 0`**, **`r ≥ 0`**, **`c ≥ 0`**, **`y ≥ 0`**, `e ∈ ℝⁿ` arbitrary, with
`e ≤ r + Be` and `c + Bᵀy ≤ y`. Then `cᵀe ≤ yᵀr`.
*Proof.* Let `e⁺ = (e)₊ ≥ 0`. Since `e ≤ e⁺` and `B ≥ 0`, `Be ≤ Be⁺`, so `e ≤ r + Be⁺`; since `r ≥ 0` and
`Be⁺ ≥ 0`, also `0 ≤ r + Be⁺`. Hence `e⁺ = max(e, 0) ≤ r + Be⁺`. L1a applied to `e⁺` gives `cᵀe⁺ ≤ yᵀr`, and
`cᵀe ≤ cᵀe⁺` because `c ≥ 0` and `e ≤ e⁺`. ∎

What the lemma does **not** need or assert: no contraction (`ρ(B)` may exceed 1; test
`test_l1_no_contraction_needed` uses `B = [[0,2],[2,0]]`, `ρ = 2`), no existence or uniqueness of `e` (it is a
statement about any given `e`), no inverse. In the PCW application `e = |x − v| ≥ 0` (from `x = F(x)`,
`|F(x) − F(v)| ≤ B|x − v|`, `r ≥ |F(v) − v|`), so L1a is the form used; the sign of `c` is free, and `c ≥ |ℓ|`
bounds `|ℓᵀ(x − v)| ≤ cᵀe`. The exact slack of the bound is (★); with `e` an exact solution of `e = r + Be` the gap is
`(dual slack)ᵀe`, zero for an exact dual solution (checked: `test_l2_l4_against_elimination`).

**Necessity of each sign hypothesis** (exact counterexamples, `n ≤ 2`, all in `Counterexamples.test_l1`; in each,
both inequality hypotheses hold and the conclusion fails):

| Dropped | Data `(B; r; c; y; e)` | `cᵀe` vs `yᵀr` |
|---|---|---|
| `e ≥ 0` in L1a (also shows `c ≥ 0` cannot replace it unless `r ≥ 0`) | `0; 0; −1; 0; −1` | `1 > 0` |
| `e ≥ 0` in L1a, with `B, c, y ≥ 0` kept | `0; −1; 0; 1; −1` (this is also "drop `r ≥ 0`" in L1b) | `0 > −1` |
| `y ≥ 0` in L1a | `0; 1; −1; −1; 0` | `0 > −1` |
| `c ≥ 0` in L1b | `0; 0; −1; 0; −1` | `1 > 0` |
| `B ≥ 0` in L1b | `[[0,−1],[0,0]]; (0,0); (1,0); (1,0); (1,−1)` | `1 > 0` |
| `y ≥ 0` in L1b | `[2]; 1; 0; −1; 0` | `0 > −1` |

Remark: if `B ≥ 0`, `c ≥ 0` and `ρ(B) < 1`, the hypothesis `c + Bᵀy ≤ y` already forces `y ≥ 0` (L4(c) applied to
`Bᵀ`), which is why the last counterexample needs `ρ(B) = 2`. So the minimal hypothesis sets are exactly
{`e ≥ 0`, `y ≥ 0`} (L1a) and {`B ≥ 0`, `r ≥ 0`, `c ≥ 0`, `y ≥ 0`} (L1b); `B ≥ 0` is never needed in L1a.

**L0 (primal comparison; the packet's "recommended first formal statement"; PROVEN, unrefereed).** Let `B ≥ 0`,
`a` a strict weight for `B`, `e, r, z ∈ ℝⁿ` with `e ≤ r + Be` and `r + Bz ≤ z`. Then `e ≤ z`. (No sign of `e`, `r`,
`z` is needed.) *Proof.* `e − z ≤ r + Be − (r + Bz) = B(e − z) ≤ B(e − z)₊`, and `0 ≤ B(e − z)₊`, so
`u := (e − z)₊ ≤ Bu`, `u ≥ 0`. Fact W: `‖u‖_a ≤ ‖Bu‖_a ≤ θ‖u‖_a` (the first since `0 ≤ u ≤ Bu`), so
`(1 − θ)‖u‖_a ≤ 0`, `u = 0`. ∎ Strictness is needed: `B = [1]`, `r = z = 0`, `e = 1` satisfies everything except
strictness and `e > z` (the packet's own control; `a − Ba = 0`).

## L2. Strict-slack repair

**L2 (PROVEN, unrefereed).** Let `K` be a real `n×n` matrix, `a, y ∈ ℝⁿ` with `a ≥ 0`, `y ≥ 0`, strict slack
`s := a − Ka > 0`, and `g ∈ ℝⁿ` arbitrary. Put `d := g − (y − Ky)` and

    α := max(0, maxᵢ dᵢ/sᵢ)          (α := 0 for n = 0),       Y := y + αa.

Then (i) `Y ≥ 0` and `(I − K)Y ≥ g`; (ii) for every real `t`: `(I − K)(y + ta) ≥ g ⇔ ∀i, dᵢ ≤ t sᵢ`; hence (iii)
`α` is the **least `t ≥ 0`** with `(I − K)(y + ta) ≥ g`.
*Proof.* (ii) `(I − K)(y + ta) = (I − K)y + t s` by linearity; subtract `(I − K)y` from both sides of `≥ g`.
(i) `α ≥ dᵢ/sᵢ` and `sᵢ > 0` give `αsᵢ ≥ dᵢ` for all `i`, so (ii) with `t = α` applies; `Y ≥ 0` because `y ≥ 0`,
`α ≥ 0`, `a ≥ 0`. (iii) If `t ≥ 0` works, (ii) gives `t ≥ dᵢ/sᵢ` for all `i`, so `t ≥ α`. ∎

Notes. (1) `K ≥ 0` and `g ≥ 0` are **not** used; they matter only for the meaning (L4 needs `K ≥ 0` to turn
`(I − K)Y ≥ g` into a bound). The checker requires `B, a, g, y ≥ 0`. (2) `α` is **not** least among all real `t`
keeping `Y ≥ 0`: `K = 0, a = 1, g = 0, y = 1` gives `α = 0` but `t = −1` gives `Y = 0`, still valid. (3) Strictness:
with `K = [1]`, `s = 0`, `g = 1`, no `Y` at all has `(I − K)Y ≥ g`; the checker rejects zero slack. A
support-restricted variant (requires only `s ≥ 0` and `sᵢ > 0` where `dᵢ > 0`, maximum over those `i`) has the same
proof and keeps the repair local; it is not implemented. (4) **Dual repair** is L2 with `K = Bᵀ` and a strict weight
`a_d` for `Bᵀ` (`a_d − Bᵀa_d > 0`); the primal weight does not serve in general: on the chain, `a = (4,1,4,1,…)` has
`(Bᵀa)₁ = 8 > 1` (transpose control, `test_chain_structure`).

## L3. Signed goal correction

**L3-real (PROVEN, unrefereed).** Let `A ∈ ℝ^{m×n}` (`m, n ≥ 0`, not necessarily square), `b ∈ ℝᵐ`,
`x, v, c, w ∈ ℝⁿ`, `z ∈ ℝᵐ`, with `Ax = b` and `|x − v| ≤ w`. Put `r := b − Av`, `C := cᵀv + zᵀr`,
`η := c − Aᵀz`. Then `cᵀx − C = ηᵀ(x − v)` and `|cᵀx − C| ≤ |η|ᵀw`.
*Proof.* `r = Ax − Av = A(x − v)`, so `zᵀr = (Aᵀz)ᵀ(x − v)` and `cᵀx − C = cᵀ(x − v) − (Aᵀz)ᵀ(x − v) = ηᵀ(x − v)`.
Then `|Σⱼ ηⱼ(x − v)ⱼ| ≤ Σⱼ |ηⱼ||x − v|ⱼ ≤ Σⱼ |ηⱼ|wⱼ`. ∎ No sign, contraction or existence hypothesis: the
statement is about every `x` that solves the system and lies in the box; existence, uniqueness and the box are the
job of whoever supplies `w` (e.g. L0 + L4 with `B ≥ |I − MA|`). `z` is arbitrary (signed, approximate).

**L3-complex (PROVEN, unrefereed).** Over `ℂ`, with the functional `x ↦ c*x = Σ conj(cⱼ)xⱼ`, put
`C := c*v + z*r` and `η := c − A*z` (`A*` the conjugate transpose). Then `c*x − C = η*(x − v)` and
`|c*x − C| ≤ Σⱼ |ηⱼ|wⱼ` whenever `Ax = b`, `|xⱼ − vⱼ| ≤ wⱼ`. *Proof.* `z*r = z*A(x − v) = (A*z)*(x − v)`; the rest
as above with `|conj(ηⱼ)| = |ηⱼ|`. ∎ The checker returns `Σ(|Re ηⱼ| + |Im ηⱼ|)wⱼ ≥ Σ|ηⱼ|wⱼ` (exact rational).

**The naive transpose fails** (`test_l3_complex_transpose_fails`): `n = m = 1`, `A = i`, `x = 1`, `v = 0`, `b = i`,
`c = 1`, `w = 1`. Solving `Aᵀz = c` gives `z = −i`, "`η = 0`", radius 0, but `C = c*v + z*r = conj(−i)·i = −1`
while `c*x = 1`: error 2 > 0. With `A*z = c`, `z = i`, `C = 1` exactly. Precisely: the pairing used for `C` and the
operator used for `η` must match; with the bilinear functional `x ↦ cᵀx` and `C = cᵀv + zᵀr`, the transpose is
correct. The packet's sentence "needs adjoint and modulus, not transpose" is right for the sesquilinear convention.

## L4. Existence from the witness

**L4(a) (no slack needed; PROVEN, unrefereed).** Let `B ≥ 0`, `r ≥ 0`, `Y ≥ 0` with `r + BY ≤ Y`. Then the
iterates `e⁽⁰⁾ = 0`, `e⁽ᵏ⁺¹⁾ = r + Be⁽ᵏ⁾` increase to a limit `e*` with `e* = r + Be*`, `0 ≤ e* ≤ Y`, and `e* ≤ Z`
for every `Z ≥ 0` with `r + BZ ≤ Z` (least nonnegative solution). *Proof.* Induction: `e⁽¹⁾ = r ≥ 0 = e⁽⁰⁾`, and
`e⁽ᵏ⁺¹⁾ − e⁽ᵏ⁾ = B(e⁽ᵏ⁾ − e⁽ᵏ⁻¹⁾) ≥ 0`; `e⁽⁰⁾ ≤ Z` and `e⁽ᵏ⁾ ≤ Z ⇒ e⁽ᵏ⁺¹⁾ ≤ r + BZ ≤ Z`. Each coordinate is
nondecreasing and bounded, so converges; `x ↦ r + Bx` is continuous, so the limit is a fixed point; `0 ≤ e* ≤ Z`
passes to the limit. ∎ (Kleene/Knaster–Tarski iteration; e.g. Ortega–Rheinboldt, ch. 13.)
Without strictness there is **no uniqueness and no bound on all solutions**: `B = [1]`, `r = 0`, `Y = 1` satisfies
the hypotheses and `e = 2` solves `e = r + Be` with `e > Y`. Each hypothesis is needed: `r ≥ 0` (`B = [1]`,
`r = −1`, `Y = 0`: `e = −1 + e` has no solution), `Y ≥ 0` (`B = [2]`, `r = 0`, `Y = −1`: no `e` with
`0 ≤ e ≤ −1`). (`test_l4_nonstrict_slack`, `test_l4_minimal_solution_without_strict_slack`.)

**L4(b) (strict slack; PROVEN, unrefereed).** Let `B ≥ 0` have a strict weight `a` (`a ≥ 0`, `a − Ba > 0`). Then:
1. `ρ(B) ≤ θ < 1`;
2. (monotonicity) for all `u ∈ ℝⁿ`: `u − Bu ≥ 0 ⇒ u ≥ 0`;
3. `I − B` is invertible and `(I − B)⁻¹ ≥ 0` (entrywise);
4. for every `r ∈ ℝⁿ` the equation `e = r + Be` has exactly one solution `e = (I − B)⁻¹r`; it satisfies `e ≤ Y` for
   **every** `Y` with `(I − B)Y ≥ r` (no sign condition on `Y`), and `e ≥ 0` if `r ≥ 0`.

*Proof.* 1. If `Bu = λu`, `u ∈ ℂⁿ \ {0}`, then `|λ||u| = |Bu| ≤ B|u|` (triangle inequality in `ℂ`), so
Fact W applied to the real vector `|u|` gives `|λ|‖u‖_a ≤ ‖B|u|‖_a ≤ θ‖u‖_a`, hence `|λ| ≤ θ`.
2. Let `u⁻ := (−u)₊ ≥ 0`. From `u ≥ Bu`: `−u ≤ B(−u) ≤ Bu⁻`, and `0 ≤ Bu⁻`, so `u⁻ ≤ Bu⁻`; Fact W gives
`‖u⁻‖_a ≤ θ‖u⁻‖_a`, so `u⁻ = 0`. 3. If `(I − B)u = 0`, apply 2 to `u` and `−u`: `u = 0`. A square matrix with trivial
kernel is invertible. For `p ≥ 0`, `u := (I − B)⁻¹p` has `u − Bu = p ≥ 0`, so `u ≥ 0` by 2; with `p` the unit
vectors, every column of `(I − B)⁻¹` is `≥ 0`. 4. Existence/uniqueness from 3. `(I − B)(Y − e) = (I − B)Y − r ≥ 0`,
so `Y − e ≥ 0` by 2; if `r ≥ 0`, `e = (I − B)⁻¹r ≥ 0` by 3. ∎ (This proof uses no limits, no Neumann series and no
Perron–Frobenius; 1 is not needed for 2-4.)

**L4(c) (exact decision; PROVEN, unrefereed).** For `B ≥ 0`: `ρ(B) < 1` ⇔ a strict weight exists ⇔ `I − B` is
nonsingular and `(I − B)⁻¹𝟙 > 0`. *Proof.* Strict weight ⇒ `ρ < 1` is L4(b)1. `ρ < 1` ⇒ the Neumann series
`Σ Bᵏ` converges to `(I − B)⁻¹ ≥ 0` (Varga, Thm 3.15), so `a := (I − B)⁻¹𝟙 = 𝟙 + Ba ≥ 𝟙 > 0` and
`a − Ba = 𝟙 > 0`. Conversely `a := (I − B)⁻¹𝟙 > 0` is a strict weight (`a − Ba = 𝟙`). ∎ This is the oracle
`spectral_radius_below_one`, cross-checked against the 2×2 characteristic polynomial on 2000 seeded matrices.

**Strictness and irreducibility.** Strict slack in *every* row is what the elementary proof uses; irreducibility is
then not needed. Nonstrict slack does not suffice: `B = [1]`, `a = 1` (`ρ = 1`); nor does nonstrict slack that is
strict in some row if `B` is reducible: `B = diag(1, 0)`, `a = (1, 1)`, `Ba ≤ a`, `Ba ≠ a`, `ρ = 1`. With `B`
**irreducible**, `a > 0`, `Ba ≤ a`, `Ba ≠ a` does imply `ρ(B) < 1` (Perron–Frobenius subinvariance /
Collatz–Wielandt; Varga ch. 2, Berman–Plemmons ch. 2); this is not used and not proved here. A witness with
`(I − B)Y ≥ g`, `Y ≥ 0` is itself a strict weight when `g > 0` (then `Y > BY ≥ 0`); when `g` has zero entries,
supply a separate strict weight `a` (L2).

**Combined use (PCW-2 pattern).** `B ≥ |I − MA|`, `r ≥ |M(b − Av)|`, strict weight `a`, `Y` from L2: by the argument of L4(b)3
`MA = I − E` with `E = I − MA` is invertible (`‖E‖_a ≤ θ < 1` via Fact W and `|Eu| ≤ |E||u| ≤ B|u|`), so `A` (square) is invertible,
`x = A⁻¹b` exists, `e := |x − v|` satisfies `e ≤ r + Be` (from `x − v = (I − MA)(x − v) + M(b − Av)`), hence
`e ≤ Y` by L0 (with `z = Y`), and `|ℓᵀ(x − v)| ≤ yᵀr` for a dual witness `y` by L1a, and `|cᵀx − C| ≤ |η|ᵀY` by L3.

## Audit of the packet (what was checked, what differs)

1. **Chain fixtures reproduced exactly.** All 12 fields × 5 sizes (n = 4, 8, 32, 128, 512) of
   `fixtures/pcw-repair.json` (SHA-256 `e5d690d2…5ca4`, matching the packet manifest) were recomputed by
   `chains.py` from the prose description of research/06 with this directory's checker and a dense exact
   elimination oracle; **no mismatch** (`test_five_chains_match_packet`). The worked sparse example of research/01
   (`q = 1/2`, fixed point `(1/32, 1/64, 1/8, 1)`, dual `y = (1, 2, 1/4, 1/32)`, bound `1/32`, global bound 16, factor
   512) is also reproduced (`test_research01_worked_sparse_example`).
2. **No mathematical error found** in the PCW statements of research/01 and research/06 that were checked (L0, L1,
   L2, L3, the ρ < 1 equivalence for `B ≥ 0`, the `B = 1, r = w = 0, e = 1` control, the δ-repair of a rounded
   supersolution). Over-hypotheses: research/06 assumes "nonnegative e, r, c, y" for the dual bound; L1a shows
   `r` and `c` need no sign. research/01's PCW-1 assumes `z ≥ 0`; L0 needs no sign on `z`.
3. **The fixture's `positive_dual` is valid but loose, increasingly with n,** and looser than the primal bound in all
   five cases: ratio to the exact `((I − B)⁻¹|r|)₀` is 1.85, 2.93, 14.7, 56.2, 119.9 (primal `Y₀`: 1.40, 1.82, 3.55,
   5.10, 1.92). Cause: the repair direction `a_d` has full support, so `β a_dᵀ|r|` grows like `n`. Seeding the dual
   repair with the exact dual solution truncated to multiples of 1/64 gives 1.00, 1.00, 1.21, 1.86, 2.86. The packet
   does not claim the dual is tighter, but a reader of the fixture could assume it; a local (support-restricted)
   repair would avoid the growth.
4. **Complex convention** (L3): "adjoint, not transpose" holds for the sesquilinear functional; with a bilinear
   functional the transpose is right. A frozen statement must fix the pairing.
5. **Reference implementation** (`reference/pcw_repair.py`, read only): does not validate `B ≥ 0` (harmless for the
   L2 algebra, needed for L4); `need(all(v >= 0 for v in g + y))` checks `g` and `y` by list concatenation (correct).
   This directory's checker validates types, shapes and signs before any arithmetic.

## Cost of exact arithmetic (`python3 measure.py`, one run, CPython 3.13.18, this container)

Bit length of `p/q` = `bitlen|p| + bitlen q`; a vector's figure is its largest entry. "witness" = residual, primal
repair, signed correction, dual repair and dual check; "direct" = dense exact elimination of `(I − B)e = g`.

Chain family (packet construction; input entries ≤ 7 bits; seeds `y = 0` primal, `|z|` dual):

| n | bits Y | bits dual y | bits R | bits e* (direct) | witness s | direct s | Y₀/e₀* | dual/e₀* | exact-seeded dual/e₀* |
|---|---|---|---|---|---|---|---|---|---|
| 4 | 13 | 4 | 13 | 10 | 0.000 | 0.000 | 1.400 | 1.850 | 1.0000 |
| 8 | 13 | 4 | 13 | 21 | 0.000 | 0.000 | 1.821 | 2.927 | 1.0000 |
| 32 | 17 | 4 | 17 | 70 | 0.001 | 0.005 | 3.547 | 14.675 | 1.2112 |
| 128 | 25 | 4 | 25 | 271 | 0.013 | 0.032 | 5.098 | 56.166 | 1.8628 |
| 512 | 29 | 4 | 29 | 1036 | 0.043 | 0.444 | 1.920 | 119.918 | 2.8597 |

Random sparse family (3 scaled random permutations, entries `k/16`, `k ≤ 4`; row and column sums ≤ 3/4; strict
weight `a = 𝟙` for `B` and `Bᵀ`; `g` entries in `{0, 1/8, …, 1}`; seeds = float fixed-point iterates rounded to
multiples of 2⁻²⁰):

| n | bits B, g | bits Y | bits dual y | bits e* | witness s | direct s | Y₀/e₀* | dual/cᵀe* |
|---|---|---|---|---|---|---|---|---|
| 4 | 7 | 46 | 44 | 24 | 0.000 | 0.000 | 1.000000 | 1.000001 |
| 8 | 7 | 48 | 36 | 50 | 0.000 | 0.000 | 1.000002 | 1.000013 |
| 32 | 7 | 42 | 40 | 213 | 0.001 | 0.008 | 1.000004 | 1.000037 |
| 128 | 7 | 45 | 40 | 845 | 0.010 | 0.299 | 1.000002 | 1.000095 |
| 256 | 7 | 47 | 44 | 1680 | 0.012 | 3.451 | 1.000001 | 1.000205 |
| 512 | 7 | 47 | 42 | 3366 | 0.043 | 48.542 | 1.000002 | 1.000706 |

Reading: witness sizes stay bounded by the input and seed sizes (≤ 48 bits here) and checking is
`O(nnz + n)` rational operations of that size, while the exact solution's bit length grows roughly linearly in `n`
(≈ 6.6 bits per unknown on the random family). Tightness is controlled by the seed: near-exact seeds give ratios
`1 + O(10⁻⁶ … 10⁻³)`; the zero/|z| seeds of the packet give factors up to 5 (primal) and 120 (dual). Caveats: the
direct baseline is a dense elimination (a sparse LU would be faster; the chain is bidiagonal, so it has no fill),
times are one run on one machine, and nothing here is a benchmark.

## Proposed Lean statement batch "PCW" (not written, not compiled)

Over `ℝ` (the checker's `ℚ` data embed). Every Mathlib name below is **unverified** and must be `#check`ed at the
repository pin before drafting (`docs/lessons.md`, rule 12): `Matrix.mulVec` (`*ᵥ`), `Matrix.vecMul`,
`dotProduct` (`⬝ᵥ`; it moved out of the `Matrix` namespace in late 2024), `Matrix.transpose` (`ᵀ`),
`Matrix.conjTranspose` (`ᴴ`), `Pi.le_def`, `dotProduct_mulVec`, `Matrix.vecMul_transpose`. Nonnegativity of a
matrix is written entrywise (`∀ i j, 0 ≤ B i j`) to avoid depending on an order instance on `Matrix`. Spectral radius
is deliberately absent (L4(b) as stated needs none).

```lean
-- PCW-L1a: dual conditional comparison (no sign on B, r, c; no contraction; any n incl. 0)
def PCWDualStatement : Prop :=
  ∀ (n : ℕ) (B : Matrix (Fin n) (Fin n) ℝ) (r c y e : Fin n → ℝ),
    0 ≤ e → 0 ≤ y → e ≤ r + B *ᵥ e → c + Bᵀ *ᵥ y ≤ y → c ⬝ᵥ e ≤ y ⬝ᵥ r

-- PCW-L1b: the same for arbitrary e when B, r, c ≥ 0
def PCWDualAnySignStatement : Prop :=
  ∀ (n : ℕ) (B : Matrix (Fin n) (Fin n) ℝ) (r c y e : Fin n → ℝ),
    (∀ i j, 0 ≤ B i j) → 0 ≤ r → 0 ≤ c → 0 ≤ y →
    e ≤ r + B *ᵥ e → c + Bᵀ *ᵥ y ≤ y → c ⬝ᵥ e ≤ y ⬝ᵥ r

-- PCW-L0: primal comparison under a strict weight
def PCWPrimalStatement : Prop :=
  ∀ (n : ℕ) (B : Matrix (Fin n) (Fin n) ℝ) (a r z e : Fin n → ℝ),
    (∀ i j, 0 ≤ B i j) → 0 ≤ a → (∀ i, (B *ᵥ a) i < a i) →
    e ≤ r + B *ᵥ e → r + B *ᵥ z ≤ z → e ≤ z

-- PCW-L2: strict-slack repair (existence of a nonnegative multiple; least one characterised)
def PCWRepairStatement : Prop :=
  ∀ (n : ℕ) (K : Matrix (Fin n) (Fin n) ℝ) (a g y : Fin n → ℝ),
    0 ≤ a → 0 ≤ y → (∀ i, 0 < (a - K *ᵥ a) i) →
    ∃ α : ℝ, 0 ≤ α ∧ 0 ≤ y + α • a ∧ g ≤ (y + α • a) - K *ᵥ (y + α • a) ∧
      ∀ t : ℝ, 0 ≤ t → g ≤ (y + t • a) - K *ᵥ (y + t • a) → α ≤ t

-- PCW-L3: signed goal correction, real, rectangular
def PCWGoalStatement : Prop :=
  ∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (x v c w : Fin n → ℝ) (z : Fin m → ℝ),
    A *ᵥ x = b → (∀ j, |x j - v j| ≤ w j) →
    |c ⬝ᵥ x - (c ⬝ᵥ v + z ⬝ᵥ (b - A *ᵥ v))| ≤ (fun j => |(c - Aᵀ *ᵥ z) j|) ⬝ᵥ w

-- PCW-L4b: strict weight ⇒ unique solution, bounded by every supersolution (no spectral radius)
def PCWExistenceStatement : Prop :=
  ∀ (n : ℕ) (B : Matrix (Fin n) (Fin n) ℝ) (a r Y : Fin n → ℝ),
    (∀ i j, 0 ≤ B i j) → 0 ≤ a → (∀ i, (B *ᵥ a) i < a i) → r ≤ Y - B *ᵥ Y →
    (∃! e : Fin n → ℝ, e = r + B *ᵥ e) ∧
    ∀ e : Fin n → ℝ, e = r + B *ᵥ e → e ≤ Y ∧ (0 ≤ r → 0 ≤ e)
```

A complex L3 would use `Fin n → ℂ`, `star c ⬝ᵥ x`, `Aᴴ *ᵥ z` and `‖·‖`; postpone it. Bite instances for the sanity
layer are the counterexamples above (each hypothesis has one with `n ≤ 2`); plants: drop `0 ≤ e` (L1a), drop
`0 ≤ y`, replace `Bᵀ` by `B` in the dual hypothesis (refuted by the chain `n = 4` data), weaken `<` to `≤` in L0/L2/L4b
(refuted by `B = [1]`), and drop `0 ≤ r` in L1b. The L2 statement's existential form should be compared, at review,
with an explicit `Finset.univ.sup'` formula (which needs a nonempty index set, so it would split `n = 0`).

**Recommendation.** Ready to draft first: **PCW-L1a** (two hypotheses, each shown necessary; proof is the one-line
identity (★) plus `Finset.sum_nonneg`; no limits, no inverse, `n = 0` trivial) together with **PCW-L3-real**
(pure algebra, rectangular). L1b, L0 and L2 are equally elementary and can join the same batch. L4b is elementary
too (rank-nullity for the inverse, no spectral theory) but heavier; a second batch.

## Prior art (classical; no novelty claim)

No logged literature sweep was run for this note; the results are textbook material. Theorem numbers marked † were
confirmed only through secondary citations (web search, 2026-12-04), not against the books.
- A. Berman, R. J. Plemmons, *Nonnegative Matrices in the Mathematical Sciences*, Academic Press 1979; SIAM Classics
  in Applied Mathematics 9, 1994: ch. 6, Thm 2.3† (equivalent conditions for nonsingular M-matrices: semipositivity
  `∃x > 0, Ax > 0`, monotonicity `Ax ≥ 0 ⇒ x ≥ 0`, inverse-positivity) = L4(b)2-3, L4(c); ch. 2 (Perron–Frobenius,
  irreducible case).
- R. S. Varga, *Matrix Iterative Analysis*, 2nd ed., Springer 2000: Thm 3.15† (`B ≥ 0`: `ρ(B) < 1` iff
  `(I − B)⁻¹` exists and equals `Σ Bᵏ ≥ 0`); Thm 2.11† (spectral-radius bounds from a positive vector,
  Collatz–Wielandt).
- J. M. Ortega, W. C. Rheinboldt, *Iterative Solution of Nonlinear Equations in Several Variables*, Academic Press
  1970 (SIAM Classics 2000), ch. 13 (monotone iterations) = L4(a).
- A. Neumaier, *Interval Methods for Systems of Equations*, CUP 1990, and S. M. Rump, "Verification methods:
  Rigorous results using floating-point arithmetic", *Acta Numerica* 19 (2010) 287-449: componentwise error bounds
  for linear systems via `|I − MA|` and positive supersolutions (the PCW-2 pattern).
- N. A. Pierce, M. B. Giles, "Adjoint recovery of superconvergent functionals from PDE approximations", *SIAM
  Review* 42 (2000) 247-264: adjoint (dual-weighted residual) correction `cᵀv + zᵀr` with error `ηᵀ(x − v)` = L3.

## Limitations

- Paper proofs are self-checked only (no fresh referee); the label is PROVEN (unrefereed). Theorem numbers marked †
  are unverified against the sources.
- The checker is a reference for exact rational data; it has no resource caps, wire format, or Rust twin, and it is
  not connected to `oscint_cert`. It never proves the *model* inequality `e ≤ r + Be` (that is the job of the
  application: `B ≥ |I − MA|`, `r ≥ |M(b − Av)|`), only the witness inequalities.
- The test oracle (`solve`) is in the same module as the checker; it is a different algorithm (elimination vs
  repair/comparison) but not an independent implementation. The chain examples reuse the packet's construction
  from its prose; agreement with the packet's numbers is evidence of correct reconstruction, not of the packet's
  physics.
- Complex L3 is checked only with exact Gaussian rationals and an `|Re| + |Im|` upper bound of the modulus.
- Timings are single runs; the dense direct baseline overstates the direct cost for sparse problems.

## Corrections of 2026-12-05 (session-22 closeout audit)

Made in place above, listed here so that the earlier text can be found in git history (f7822ba):
the status line (the files are in whole-tree stamp manifests; no statement is stamped); the provenance of the chain
parameters (taken from the packet's reference code, not rebuilt from its prose); who ran which packet code; and the
"Combined use" paragraph, which had named `I − MA` where the invertible operator is `MA = I − E`. A closeout reviewer
checked L0, L1a, L1b, L2, L3 and L4 line by line and found each correct as stated
(`review/2026-12-05-session22-closeout-answers.md`, area R4); that is a check by one reviewer, not a referee's report.
The correct way to run the tests is the one above, from this directory: `python3 -m unittest -v test_pcw`.
