<!--
SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>

SPDX-License-Identifier: CC-BY-4.0
-->

# Proof route of batch SIM (SIM-ENTRY-2, SIM-ENTRY-8)

Written after the blind pre-proof reviews (answers `review/2026-12-04-SIM-preproof-answers.md`, in the manifest of
stamp `stamps/20261204T152441Z-2510460a7767`). The blueprint `Blueprint/SimEntry.lean` states each part as a proposition, and the assembly
`OscInt/Front/SimEntryAssembly.lean` derives the two frozen statements from them and from the proved HOP-E
(`OscInt.API.hopEntry`); both compile before any part is proved. Every Mathlib name below was `#check`ed at the pin
and is listed in `MathlibNames.lean` (section "Batch SIM"); two names of the first draft that do not exist at
the pin (`Complex.norm_eq_abs`, `Complex.norm_mul_I`) were removed before this text was committed. No new mathematics: both statements are HOP-E at one set
of data followed by exact arithmetic (`docs/statements.md`, "Batch SIM").

Notation. `S = simChainOffsets = {+1, −1}`; `c = simC = 1` (Gaussian integers); `D = 1`; `a = 1`, `b = 10`; `y = 0`;
`x = +1 = fun _ => 1`. HOP-E's time is `((1 : ℤ) : ℝ) / ((10 : ℕ) : ℝ)`, equal to the frozen `1/10` (`norm_num`).

## 1. Plan

| Part | Proposition (`Blueprint/SimEntry.lean`) | Content | Method |
|---|---|---|---|
| S1 | `SimDataFacts` | `IsHermitianHopping 1 S (fun _ => 1)`; `1 = toComplex (c z) / ((1 : ℕ) : ℂ)` on `S` | membership of `−z` by `decide` on the two elements (the sanity layer's `neg_mem`); `conj 1 = 1` (`map_one`); `Nat.cast_one`, `div_one`, `map_one` |
| S2 | `SimNumeratorFacts` | `gaussTaylorNum … 2 (+1) = ⟨0, 20⟩`, `… 8 (+1) = ⟨0, 401187357200⟩` | `decide` (kernel evaluation of the frozen recurrence), as `pm_eighth` (`N = 2`) and `pm_one` (`N = 6`) in the CHEB sanity layer |
| S3 | `SimMassFacts` | `gaussMass 1 S c 1 = 2` | as `gaussMass_pm`: `decide` on the integer sum, `Int.cast_sum`, `norm_num` |
| S4 | `SimArithmeticFacts` | for every `w : ℂ`, the six HOP-E clauses at the explicit `P` and `r` give the four clauses of each statement | see section 2 |
| A | assembly (compiled) | `hopEntry_sim`: HOP-E at the data with S1, S3 and the time rewritten; `simEntryTwo_of`, `simEntryEight_of` rewrite the numerator by S2 and apply S4 | |

## 2. Part S4 (arithmetic)

`P = toComplex ⟨0, A⟩ / ((10 · 1)^N · N!)`: `toComplex ⟨0, A⟩ = A i` (`GaussianInt.toComplex_def'`), and the
denominator is a positive natural number cast to `ℂ`, so `P = (q : ℝ) i` with `q = A/(10^N N!)`: `q = 20/200 = 1/10`
and `q = 401187357200/4032000000000 = 143281199/1440000000`. Hence `P.re = 0`, `P.im = q` and `‖P‖ = q`
(`Complex.norm_def`, `Complex.normSq_apply`, `Real.sqrt_sq` with `q ≥ 0`; for the squared clauses
`Complex.sq_norm`, `‖w‖² = normSq w`).
`r = hopRadius 2 (1/10) N = (|1/10| · 2)^{N+1}/(N+1)!`: `1/750` and `1/708750000000` (`norm_num [hopRadius,
Nat.factorial, abs_of_pos]`). Then: the first two HOP-E clauses are the first two SIM clauses after `P.re = 0`,
`P.im = q`; `q − r > 0` gives `max 0 (q − r) = q − r` and `q + r < 1` gives `min 1 (q + r) = q + r`, and the last two
HOP-E clauses are the probability clauses after `norm_num` evaluates `(q ∓ r)²` (exact rationals: `(74/750)²`,
`(76/750)²` and the two SIM-ENTRY-8 ends). Clauses three and four of HOP-E (the modulus) are not used.

## 3. Costs and risks

- `decide` at `N = 8`: the recurrence `gaussWalk` is not memoised; with two offsets it follows `2^k` paths for each
  `k ≤ 8`, about a thousand Gaussian-integer steps on numbers below `10^13` (binary `Int`/`Nat` in the kernel). `pm_one`
  (`N = 6`, `b = 1`) compiles this way; referee A of the pre-proof review flagged `N = 8` as possibly heavier. If the
  kernel is slow, the fallback states the walk values `W_k(x)` on the reachable sites as small lemmas proved by
  `decide` and rewrites `gaussTaylorNum` with them. `native_decide` is excluded.
- S4 at `N = 8` asks `norm_num` for rationals with up to 27 digits; no difficulty expected (exact arithmetic).
- `hopEntry`'s conclusion uses `let`; the assembly passes it through `rw` on closed subterms only (the time, the mass,
  the numerator), never under a binder that captures them.

## 4. Order and records

Blueprint and assembly compiled on 2026-12-04 (`lake build Blueprint.SimEntry OscInt.Front.SimEntryAssembly`, exit 0;
`#print axioms` of `hopEntry_sim`, `simEntryTwo_of`, `simEntryEight_of`: propext, Classical.choice, Quot.sound) before
any part is proved. Next: a route referee on this text, the blueprint and the assembly; then the parts S1 to S4 and
the final theorems `OscInt.API.simEntryTwo` and `OscInt.API.simEntryEight` in a final module `OscInt.Front.SimEntryFinal`.

## 5. Route referee (2026-12-04)

Route accepted, no BLOCKER and no MAJOR (answers `review/2026-12-04-SIM-route-answers.md`). Read with the text above:
in S2 the order of attempts is plain `decide`, then `decide +kernel` (evaluation by the kernel only, as elsewhere in
the repository; not `native_decide`), then the walk values as small lemmas. In S4 the denominator of `P` is a product
of casts, and `P.re`, `P.im` are computed as in `pm_eighth` (`norm_num [GaussianInt.toComplex_def', Nat.factorial,
map_ofNat]`). The radius is `hopRadius 2 (((1 : ℤ) : ℝ) / ((10 : ℕ) : ℝ)) N` with the casts of HOP-E (as the blueprint
states), evaluated by `norm_num [hopRadius, Nat.factorial, abs_of_pos]`. `Complex.sq_norm` is not needed.
