# Batch CONE: planted controls of the sanity layer (docs/lessons.md, rules 8 and 9)

Written by the CONE sanity agent on 2026-12-01 (UTC), against the DRAFT statements (not frozen). Generator run
2026-12-01T00:54:45Z to 2026-12-01T01:12:07Z UTC, exit code 0 (`problems: 0`). The draft statement text was not changed:

- `OscInt/Statements/FiniteRangeCone.lean`, SHA-256 0976100a670d1aa755c04a472d7b6898301d083aa1045e3e4d914a692026fb94
  at the start of this work (2026-11-30T23:57:12Z) and after the generator run (2026-12-01T01:12:25Z). This is
  identical to the copy `stmt/FiniteRangeCone.lean` from which the generator reads the statement text (the generator
  asserts the hash). The module itself is the repository's built `.olean` (modified 2026-11-30 23:44 UTC, as the
  source). The repository's
  HEAD was not read: the brief forbids any git command in the repository; the statement prose is that of commit
  45c28f3 according to the brief.
- Sanity layer `FiniteRangeConeSanity.lean` (namespace `OscInt.API.FiniteRangeConeSanity`, 94 theorems and 4
  definitions), SHA-256 49c4c2bcca807851e0157d5673564b743cc62d96ae2158497363799554c9f656. It compiles with the brief's
  command with no output (`sanity-compile.out`). Guard (the repository's prebuilt `tools/target/release/guard`, run on
  a scratch root holding the file under `OscInt/Front/`, a root module that only imports it, and an empty
  `Blueprint/`): `sanity-guard.out` (0 violations, 94 theorem declarations); its negative control (a planted
  `native_decide` and an `attribute` line) is rejected with both violations (`sanity-guard-negative-control.out`).
  `#print axioms` of all 94 theorems: `sanity-axioms.out`; all 94 use exactly propext, Classical.choice and
  Quot.sound. Every global name used by the layer and the witnesses is `#check`ed at the pin:
  `mathlib-checks.lean.txt`, `mathlib-checks.out` (217 names, Mathlib and repository, exit 0).
- Generator `plants_cone.py.txt` (= `gen/plants_cone.py`), plant table `plants_list.py.txt` (= `gen/plants_list.py`),
  README writer `readme_cone.py.txt`, compile wrapper `lean.sh.txt`; their SHA-256 are in `SHA256SUMS.txt`.
- Data from the repository's built modules: the FRG and PRP sanity layers (`hermS1`, `hermH1`, `isHermitian_herm1`,
  `herm1C`, `herm1_eq_c`, `norm_hermH1_e`, `pmS`, `pmH`, `isHermitian_pm`, `hopMass_pm`, `expSol`,
  `expSol_solution`, `const_solution`, `not_hermitian_onsite`, `enclosure_herm1`, `herm1_centre`, `sqrt5_bounds`,
  `hopEntry_centre_herm1`, `hopEntry_radius_herm1`, ...) and the PROVED theorems `OscInt.API.finiteRangeExistsUnique`
  (FRG-E), `finiteRangeNorm` (FRG-N), `finiteRangeEnclosure` (PROP-P), `finiteRangeRecurrence` (PROP-R) and `hopEntry`
  (HOP-E).

Harness. The brief's command, `cd /home/user/lean-oscillatory && nice -n 10 lake env lean -DautoImplicit=false F.lean`
(Lean 4.35.0), wrapped in `gen/lean.sh`, which holds a lock so that this agent runs one Lean process at a time.
That command writes no `.olean`, so the sanity layer is not imported but INLINED: every generated file is the layer's
imports, the whole body of `FiniteRangeConeSanity.lean` verbatim, then the copies. Nothing in the repository was
written. Before this run, the 30 witnesses were compiled together once in one scratch file (each in its own
namespace, generator option `TEST=1`) to debug them; that file is not part of the record. An earlier full run of the
generator (started 2026-12-01T00:33:45Z) was stopped by the agent at about 00:38 after 26 compiles (plants W-a to T-a
and two files of T-b): its unplanted copies of the plants in a definition named the copied definition, so the copied
sanity proofs, which rewrite with lemmas about the original definition, failed in `ok-W-f` (the `rfl` theorem
compiled). The generator was changed so that the unplanted statement copy names the original definitions and each
definition copy is checked by its own `rfl` theorem (`O_eq_coneRate`, `O_eq_coneExpMajorant`). A second, complete
run (2026-12-01T00:38:57Z to 00:53:21Z, `problems: 0`, the same 30 verdicts as below) inlined the previous version of
the sanity layer (SHA-256 09b9166938074363d31ba4057b307aba8847973c2755450b7d13306b5e4d4387), whose `hopTail_pm` used
only CONE-E's amplitude clause; its log showed `plant-E-a` accepted by the copied sanity proofs, i.e. no form-B theorem
exercised CONE-E's tail clause. `hopTail_pm` was extended to the tail clause and the generator was run again (this
run). Every file of the two earlier runs has been overwritten by this run (the same file names) and none of their
output is used.

Copied-script rejections: all 30 `plant-` files are rejected by the copied sanity proofs, including the five
weakenings, the three equivalent plants and the strengthening. A script rejection is therefore not evidence
(lessons 44); only the `witness-` files decide the outcome.

Method (as batches PRP and SPLIT, extended to plants in a definition):
- `ok-`: an unplanted copy `O_<statement>` (preceded by unplanted copies `O_<definition>` of the definitions the plant
  mutates), theorems `O_eq_<name> : O_<name> = <name> := rfl` for each copy (the copies are the draft; the unplanted
  statement copy names the original definitions, so that the copied sanity proofs apply), and renamed copies of every
  sanity declaration whose text names the statement or an earlier copied declaration. It must compile. All 30
  compile, with no warning; all 30 witnesses compile, with no warning.
- `plant-`: the same files with the plant's textual mutation (prefix `P_`; a mutated definition of the statement file,
  `coneRate` or `coneExpMajorant`, is copied as `P_<definition>` and the planted statement names it), without the
  `rfl` theorem. Whether the copied sanity proofs reject it is recorded, but a rejection there is never counted as a
  detection.
- `witness-`: the planted copy plus compiled theorems, each with `#print axioms`; a witness counts only if it compiles
  and every theorem depends on a subset of propext, Classical.choice and Quot.sound.

Witness kinds:

| kind | compiled evidence | outcome |
|---|---|---|
| `not` | ¬ planted, from closed data (explicit solutions, exact computation) and PROVED theorems | DETECTED |
| `weak` | draft → planted | TRUE WEAKENING |
| `equiv` | draft → planted and planted → draft | NOT DETECTABLE (equivalent) |
| `strong` | planted → draft, no refutation | NOT DETECTED (strengthening) |
| `none` | no witness | NOT DETECTED (not used) |

No file proves, or uses a proof of, CONE-W, CONE-T, CONE-A, CONE-X or CONE-E; every theorem about one takes it as a
hypothesis.

## Outcome

30 plants: 21 DETECTED, 5 TRUE WEAKENING, 3 NOT DETECTABLE (equivalent), 1 NOT DETECTED (strengthening).

| plant | statement | mutation | outcome | evidence |
|---|---|---|---|---|
| W-a | CONE-W | factor 2 dropped from the exponent (exp(\|t\| B_q)) | DETECTED | `{e, −e}`, `h = 1`, `q = 100`, `t = 1/50`: weighted sum `> 899/100 > e² > exp(\|t\| B_q)` (PROP-P at `0, e, 2e`) |
| W-b | CONE-W | weight centred at 0 (w_q(x) in place of w_q(x − y)) | DETECTED | `{e, −e}`, `h = 1`, datum `δ_e`, `q = 2`, `t = 0`: `w_2(e)² \|u(0, e)\|² = 4 > 1` |
| W-c | CONE-W | q_j ≥ 0 in place of q_j > 0 | DETECTED | `d = 2`, `{±(1, 1), ±(1, −1)}`, `h = 1`, `q = (0, 100)`, `t = 1/20`: `B_q = 0`, `w(0, 2)² \|u\|² ≥ 10⁸ (73/30000)² > 1` |
| W-d | CONE-W | IsHermitianHopping dropped | DETECTED | `d = 0`, `h(0) = −i`, `u = e^t δ_0`, `t = 1`: `B_q = 0`, weighted sum `e² > 1` |
| W-e | CONE-W | weight w_q in place of w_q² | TRUE WEAKENING | draft → planted compiled: `w\|u\|² ≤ (w²\|u\|² + \|u\|²)/2`, `Σ\|u\|² = 1` (PROVED FRG-N), `exp(2\|t\| B_q) ≥ 1` |
| W-f | CONE-W | rate B_q without its factor 1/2 | TRUE WEAKENING | draft → planted compiled: the planted rate is `2 B_q ≥ B_q` (`B_q ≥ 0`) |
| W-g | CONE-W | mirrored centre w_q(y − x) in place of w_q(x − y) | NOT DETECTABLE (equivalent) | both directions compiled: the statement at `q⁻¹` (`w_{q⁻¹}(z) = w_q(−z)`, `B_{q⁻¹} = B_q`; `weighted_mirror`) |
| T-a | CONE-T | Q in place of Q² | TRUE WEAKENING | draft → planted compiled: for `Q ≥ 1`, `E/Q² ≤ E/Q`; for `Q < 1`, `E/Q ≥ 1` and the cap decides |
| T-b | CONE-T | cap min 1 dropped | TRUE WEAKENING | draft → planted compiled: `min 1 b ≤ b` |
| T-c | CONE-T | event w_q(x − y) > Q in place of w_q(x − y) ≥ Q | NOT DETECTABLE (equivalent) | both directions compiled: `{Q < w} ⊆ {Q ≤ w}`; conversely `{Q ≤ w} ⊆ {Q′ < w}` for `Q′ < Q` and `Q′ → Q⁻` |
| T-d | CONE-T | Q ≥ 0 in place of Q > 0 | DETECTED | `d = 1` complex data, `q = 2`, `t = 1`, `Q = 0`: the series is `‖u(1)‖² = 1` (PROVED FRG-N), the bound `min 1 0 = 0` |
| T-e | CONE-T | Q³ in place of Q² | DETECTED | `{e, −e}`, `h = 1`, `q = 100`, `t = 1/50`, `Q = 10⁴`: `\|u(t, 2e)\|² ≥ 3.99 · 10⁻⁸ > e⁴/10¹²` (PROP-P) |
| T-f | CONE-T | factor 2 dropped from the exponent (exp(\|t\| B_q)/Q²) | DETECTED | `{e, −e}`, `h = 1`, `q = 100`, `t = 1/20`, `Q = 10⁶`: `\|u(t, 3e)\|² ≥ (249/12000000)² > e⁵/10¹²` (PROP-P) |
| A-a | CONE-A | w_q² in place of w_q | DETECTED | `{e, −e}`, `h = 1`, `q = 20`, `t = 1/10`, `x = e`: `exp(399/200)/400 < e²/400 < 2/25 ≤ \|u\|` (PROP-P) |
| A-b | CONE-A | q_j ≥ 0 in place of q_j > 0 | DETECTED | `{e, −e}`, `h = 1`, `q = 0`, `t = 1/10`, `x = e`: `w_0(e) = 0`, bound `min 1 0 = 0 < 2/25 ≤ \|u\|` |
| A-c | CONE-A | IsHermitianHopping dropped | DETECTED | `d = 0`, `h(0) = −i`, `u = e^t δ_0`, `t = 1`: `\|u(1, 0)\| = e > 1` |
| A-d | CONE-A | t in place of \|t\| | DETECTED | `{e, −e}`, `h = 1`, `q = 20`, `t = −1/10`, `x = e`: `exp(−399/200)/20 < 1/90 < 2/25 ≤ \|u\|` (PROP-P) |
| A-e | CONE-A | exponent halved (exp(\|t\| B_q/2)) | DETECTED | `{e, −e}`, `h = 1`, `q = 100`, `t = 3/50`, `x = 3e`: `exp(29997/10000)/10⁶ < e³/10⁶ < 3.57 · 10⁻⁵ ≤ \|u\|` (PROP-P) |
| X-a | CONE-X | x/2^j ≤ n + 2 in place of x/2^j < n + 2 | DETECTED | `x = 2`, `n = j = 0`: `E_{0,0}(2) = 1 < e²` (the tail divides by `0`) |
| X-b | CONE-X | tail denominator 1 − x₀/(n + 1) in place of 1 − x₀/(n + 2) | DETECTED | `x = 1`, `n = j = 0`: the planted majorant is `1 + 1/0 = 1 < e` |
| X-c | CONE-X | tail term dropped (partial sum only) | DETECTED | `x = 1`, `n = 1`, `j = 0`: the planted majorant is `1 + 1 = 2 < e` |
| X-d | CONE-X | hypothesis 0 ≤ x dropped | DETECTED | `x = −1`, `n = j = 0`: `E_{0,0}(−1) = 1/3 < e⁻¹` |
| X-e | CONE-X | tail denominator 1 − x₀/(n + 3) in place of 1 − x₀/(n + 2) | DETECTED | `x = 1/2`, `n = j = 0`: the planted majorant is `8/5 < 1 + 1/2 + 1/8 ≤ e^{1/2}` |
| X-f | CONE-X | tail factorial n! in place of (n + 1)! | TRUE WEAKENING | draft → planted compiled: `n! ≤ (n + 1)!` enlarges the tail (base nonnegative, power monotone) |
| E-a | CONE-E | tail bound E_{n,j}(\|t\| B′) in place of E_{n,j}(2\|t\| B′) | DETECTED | `{e, −e}` as `c = 1`, `D = 1`, `q = 100`, `t = 1/20`, `n = 1`, `j = 2`, `Q = 10⁶`: `E_{1,2}(9999/2000) < 166`, `\|u(t, 3e)\|² > 166/10¹²` (PROP-P) |
| E-b | CONE-E | hypothesis 2\|t\| B′/2^j < n + 2 dropped | DETECTED | `{e, −e}` as `c = 1`, `D = 1`, `q = 2`, `t = 2`, `n = j = 0`: `E_{0,0}(\|t\| B′) = E_{0,0}(3) = −5`, a negative bound at every site |
| E-c | CONE-E | rate B_q in place of B′_q (\|h\| in place of (\|Re c\| + \|Im c\|)/D) | NOT DETECTED (strengthening) | planted → draft compiled (`B_q ≤ B′_q`, `E_{n,j}` nondecreasing): a strengthening; it follows from CONE-T, CONE-A and CONE-X by the argument of CONE-E itself (not compiled), so no datum can refute it if those hold |
| E-d | CONE-E | hypothesis 0 < D dropped | NOT DETECTABLE (equivalent) | both directions compiled: at `D = 0`, `h = 0` on `S`, `B′ = 0`, the solution is constant and the conclusion holds (`hopTail_D_zero`) |
| E-e | CONE-E | hypothesis h = c/D on S dropped | DETECTED | `{e, −e}`, `h = 1`, numerators `c = 0`, `D = 1`, `q = 20`, `t = 1/10`, `x = e`: `B′ = 0`, bound `1/20 < 2/25 ≤ \|u\|` |
| E-f | CONE-E | IsHermitianHopping dropped | DETECTED | `d = 0`, `c(0) = −i`, `D = 1`, `u = e^t δ_0`, `t = 1`: `B′ = 0`, `\|u(1, 0)\| = e > 1` |

Equivalences, weakenings and the strengthening (what the drafts' sanity data cannot see):
- E-d: `0 < D` does not bite in CONE-E. At `D = 0` Lean's `a/0 = 0` makes the hypothesis `h = c/D` say `h = 0` on
  `S`, and `B′_q = 0`; the unique solution is the constant `δ_y` (PROVED FRG-E with `const_solution`), and both
  conclusions hold with `E_{n,j}(0) = 1` (`hopTail_D_zero`, unconditional, for every `d`, `S`, `c`, `q`, `y`, `t`,
  `n`, `j`). So deleting the hypothesis gives an equivalent statement. Harmless, but the hypothesis is idle.
- T-c: the event `Q < w_q(x − y)` gives an equivalent statement: one direction by inclusion of the events, the other
  by applying the planted copy at every `Q′ < Q` and letting `Q′ → Q⁻` (the bound is continuous in `Q > 0`).
- W-g: `w_q(y − x)` in place of `w_q(x − y)` gives an equivalent statement, because the statement quantifies over all
  positive `q` and `w_{q⁻¹}(z) = w_q(−z)`, `B_{q⁻¹} = B_q` (`coneWeight_inv`, `coneRate_inv`, `weighted_mirror`). For a
  fixed `q` the two are different (mirrored) bounds; only the family is the same.
- W-e, W-f, T-a, T-b, X-f are true weakenings (draft → planted compiled): `w_q` in place of `w_q²` in CONE-W (by
  `w ≤ (w² + 1)/2` and `Σ |u|² = 1`), the rate without its `1/2`, `Q` in place of `Q²`, the cap dropped, `n!` in place
  of `(n + 1)!` in the tail of `E_{n,j}`.
- E-c: `B_q` in place of `B′_q` throughout CONE-E (hypothesis and both bounds) is a strengthening (planted → draft
  compiled, from `B_q ≤ B′_q` and the monotonicity of `E_{n,j}` on `[0, (n + 2) 2^j)`, `coneExpMajorant_mono`). It is
  not refuted and cannot be if CONE-T, CONE-A and CONE-X hold, since the planted copy then follows by the argument of
  CONE-E itself (`exp(2|t| B_q) ≤ E_{n,j}(2|t| B_q)` by CONE-X under the planted hypothesis); that implication is the
  CONE-E assembly and was not compiled. Recorded NOT DETECTED, as rule 9 asks for an unrefuted plant.

Every hypothesis and every part bites (sanity layer, unconditional, `FiniteRangeConeSanity.lean`):
- CONE-W: `bite_weighted_hermitian` (`d = 0`, `h(0) = −i`), `bite_weighted_pos` (`d = 2`, `q = (0, 100)`; in `d = 1`,
  `q = 0` does not break CONE-W, `weighted_q_zero_dim1`), `bite_weighted_factor` (the factor `2`: `q = 100`,
  `t = 1/50`, weighted sum `> 899/100 > e²`), `bite_weighted_centre` (`x − y`).
- CONE-T: `bite_tail_zero` (`Q = 0`), `bite_tail_cube` (`Q³`), `bite_tail_factor` (the factor `2`),
  `bite_tail_centre`, `bite_tail_hermitian`, `bite_tail_pos`.
- CONE-A: `bite_amp_pos` (`q = 0`), `bite_amp_square` (`w²`), `bite_amp_time` (`t` for `|t|`), `bite_amp_half` (the
  constant `1` in the exponent cannot be halved), `bite_amp_hermitian`, `bite_amp_centre`.
- CONE-X: `bite_exp_hyp` (`x/2^j = n + 2`), `bite_exp_nonneg` (`x = −1`), `bite_exp_parts` (tail term, `n + 1` and
  `n + 3` for `n + 2`, `(n + 2)!` for `(n + 1)!`, `x/2^{j+1}` for `x/2^j`, the power `2^j`).
- CONE-E: `bite_hopTail_j` (the hypothesis on `j`: `E_{0,0}(3) = −5`), `bite_hopTail_numerators` (`h = c/D`),
  `bite_hopTail_hermitian`, `bite_hopTail_pos`, `bite_hopTail_factor` (the factor `2` in the tail argument); `0 < D`
  does not bite (`hopTail_D_zero`, above).
The witnesses of the 21 detected plants cite these theorems (X-b, X-c, X-e compute the planted majorant directly), so
each plant confirms its bite inside the planted statement.

The factor `2` of CONE-W (and of CONE-T, and in CONE-E's tail argument) was expected to be out of reach, since it
fails only for large `|t| B_q`, where `u` is a Bessel function. It is in reach: `|t| B_q ≈ 2` at small `t` with a large
`q` (`q = 100`, `t = 1/50`), where the Taylor polynomial of order 2 or 3 encloses `u` at the sites `0, e, 2e, 3e` to
within `0.5%` (PROVED PROP-P), and `q^{2x}` carries the small amplitudes to order one. The weighted sum is
then at least `899/100` (true value `I₀(4) ≈ 11.3`) against `e^{|t| B_q} < 7.39`.

## Generator log

`SUMMARY.txt` is the verbatim generator log. It ends with the run times.

## File hashes (SHA-256)

`SHA256SUMS.txt` in this directory, written after the run by `sha256sum`.
