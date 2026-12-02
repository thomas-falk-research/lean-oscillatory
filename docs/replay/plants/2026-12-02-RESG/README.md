# Batch RESG: planted controls of the sanity layer (docs/lessons.md, rules 8 and 9)

Written by the RESG sanity agent on 2026-12-02 (UTC), against the DRAFT statements (not frozen). Generator run
2026-12-02T19:09:31Z to 2026-12-02T19:55:25Z UTC, exit code 0 (`problems: 0`). The draft statement text was not
changed:

- `OscInt/Statements/GlobalResidual.lean`, SHA-256 b87c8ae1433f1609a10ac36f26f70d8de34e102078b5347dd4364b29338fb6f8
  when it was copied from the lead's draft and first compiled (2026-12-02T18:31:53Z; it compiled as written, with no
  output) and after the generator run (2026-12-02T19:55:51Z). This is identical to the copy
  `stmt/GlobalResidual.lean` from which the generator reads the statement text (the generator asserts the hash). The
  work tree is the git worktree `wt-resg` (branch `wt/resg`) at commit 2919fc8, with the statement file, the sanity
  layer, the challenge file and the comparator file added and not yet committed at the time of the run; the module
  `OscInt.Statements.GlobalResidual` is that worktree's built `.olean` (2026-12-02 18:32 UTC).
- Sanity layer `OscInt/Front/GlobalResidualSanity.lean` (namespace `OscInt.API.GlobalResidualSanity`, 135 theorems
  and 18 definitions), SHA-256 5b94c577562dd38537079c4db6adfdb3e5b82b920f38e3f6713c6ef54184742d. It compiles with the
  command of `lean.sh.txt` with no output (`sanity-compile.out`). Guard (the repository's `tools/target/release/guard`,
  run on a scratch root holding the file under `OscInt/Front/`, a root module that only imports it, and an empty
  `Blueprint/`): `sanity-guard.out` (0 violations, 135 theorem declarations); its negative control (a planted
  `native_decide` and an `attribute` line) is rejected with both violations (`sanity-guard-negative-control.out`).
  `#print axioms` of all 135 theorems: `sanity-axioms.out`; all 135 use exactly propext, Classical.choice and
  Quot.sound. Every global name used by the layer and the witnesses is `#check`ed at the pin:
  `mathlib-checks.lean.txt`, `mathlib-checks.out` (225 names, Mathlib and repository, exit 0; written by
  `names_check.py.txt`).
- Tools, read from the running programs: Lean (version 4.35.0, x86_64-unknown-linux-gnu, commit
  eb6cafb7290e8bd5f2937522d8d804f58f02bafc, Release); Lake version 5.0.0-src+eb6cafb (Lean version 4.35.0); Mathlib
  at 56a005855ea17e0b0958f73ec801ae140b0a1679 (`lake-manifest.json`); Python 3.13.18 for the generator and the
  numeric cross-check; Linux 6.18.44-fc-v1098, 4 processors.
- Generator `plants_resg.py.txt` (= `gen/plants_resg.py`, the batch-CONE generator with one change: a plant in a
  definition is copied together with every later definition of the statement file that names it), plant table
  `plants_list.py.txt` (= `gen/plants_list.py`), README writer `readme_resg.py.txt`, compile wrapper `lean.sh.txt`,
  numeric cross-check `resg_data.py.txt` with its output `resg_data.out`; their SHA-256 are in `SHA256SUMS.txt`.
- Data from the repository's built modules: the FRG and PRP sanity layers (`hermS1`, `hermH1`, `isHermitian_herm1`,
  `rangeTwoS`, `rangeTwoH`, `isHermitian_rangeTwo`, `triS`, `pmS`, `pmH`, `isHermitian_pm`, `hopMass_pm`, `pm0`,
  `pm1`, `siteDelta_one_zero`, `expSol`, `expSol_solution`, `const_solution`, `isHermitian_empty`,
  `isHermitian_dim0`, `not_hermitian_onsite`, `hopApply_delta0`, `taylorSum_one`, `sin_one_gt`, `cos_one_lt`,
  `norm_exp_I_sub_one`, ...) and the PROVED theorems `OscInt.API.finiteRangeExistsUnique` (FRG-E), `finiteRangeNorm`
  (FRG-N) and `finiteRangeTaylor` (FRG-T).

Harness. The command `nice -n 10 lake env lean -DautoImplicit=false F.lean` in the worktree (Lean 4.35.0), wrapped in
`gen/lean.sh`, which holds a lock so that this agent runs one Lean process at a time. That command writes no
`.olean`, so the sanity layer is not imported but INLINED: every generated file is the layer's imports, the whole
body of `GlobalResidualSanity.lean` verbatim, then the copies. Before this run, the 41 witnesses were compiled
together in one scratch file (each in its own namespace, generator option `TEST=1`) to debug them; that file is not
part of the record. Its first compile (2026-12-02T19:07:35Z) left errors in the proof scripts of five witnesses (G-l
and D-e: the name of a monotonicity lemma for `+`; B-a: a simp set that did not evaluate a squared norm; B-c: a
lemma about `ℕ`; D-g: a superfluous closing tactic) and linter warnings in six (G-b, G-h, G-f, B-d, G-v, G-u); the
scripts were corrected, the mutation of G-f and B-d was rewritten so that the planted `resSupport` is literally `T`
with its unused argument renamed `_S`, and the second compile had no error and no warning. No verdict, datum or
mutated meaning changed between the two. This is the only full run of the generator. While it ran, the same lock
served the other compiles by this agent (those of `names_check.py`, `sanity-axioms`, `sanity-compile`, and one
`lake build OscInt.API Challenge`), so the times in `SUMMARY.txt` include waiting for the lock.

Copied-script rejections: all 41 `plant-` files are rejected by the copied sanity proofs, including the two
weakenings and the four equivalent plants (the copied proofs rewrite with lemmas about the original definitions, or
apply an inequality of the original shape). A script rejection is therefore not evidence (lessons 44); only the
`witness-` files decide the outcome.

Method (as batches PRP, SPLIT and CONE):
- `ok-`: an unplanted copy `O_<statement>` (preceded by unplanted copies `O_<definition>` of the definitions the plant
  mutates and of the later definitions that name them), theorems `O_eq_<name> : O_<name> = <name> := rfl` for each
  copy (the copies are the draft; the unplanted statement copy names the original definitions, so that the copied
  sanity proofs apply), and renamed copies of every sanity declaration whose text names the statement or an earlier
  copied declaration. It must compile. All 41 compile, with no warning; all 41 witnesses compile, with no warning.
- `plant-`: the same files with the plant's textual mutation (prefix `P_`; a mutated definition of the statement file
  is copied as `P_<definition>`, as is every later definition that names it, and the planted statement names the
  copies), without the `rfl` theorems. Whether the copied sanity proofs reject it is recorded, but a rejection there
  is never counted as a detection.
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

No file proves, or uses a proof of, RES-G, RES-B or RES-D; every theorem about one takes it as a hypothesis.

## Outcome

41 plants: 35 DETECTED, 4 NOT DETECTABLE (equivalent), 2 TRUE WEAKENING.

| plant | statement | mutation | outcome | evidence |
|---|---|---|---|---|
| G-a | RES-G | resCoeff: j ≤ N in place of j < N (the entry v_{N+1} is read) | DETECTED | `d = 0`, `h(0) = 1`, `t = 1`, `N = 0`, `v_0 = 1`, `v_1 = i`: planted `r_0 = v_1 − i v_0 = 0`, `E = 0`, but `\|e^{i} − 1\| > 1/2` |
| G-b | RES-G | resCoeff: factor j in place of j + 1 | DETECTED | `S = ∅`, `candL` (`N = 1`), `f = v_0`, `s = 1`: planted `r_0 = 0 · v_1`, `E = 0`; the error at the site `2` is `5` |
| G-c | RES-G | resCoeff: + i t H v_j in place of − i t H v_j | DETECTED | `d = 0`, `h(0) = 1`, `t = 1`, `N = 1`, `V = 1 − s i`: planted `E = 1/3`, but `\|e^{i} − (1 − i)\| ≥ 1 + sin 1 > 11/6` |
| G-d | RES-G | resCoeff: the factor i dropped (t H v_j in place of i t H v_j) | DETECTED | `d = 0`, `h(0) = 1`, `t = 1`, `N = 1`, `V = 1 + s`: planted `E = 1/3`, but `\|e^{i} − 2\| ≥ 2 − cos 1 ≥ 13/9` |
| G-e | RES-G | resCoeff: v_j in place of v_{j+1} in the derivative term | DETECTED | `S = ∅`, `candL`, `f = v_0`, `s = 1`: planted `r_0 = v_0`, `E = \|v_0\|² = 10 < 25`; the error at the site `2` is `5` |
| G-f | RES-G | resSupport: the interior T only (the exterior T + S dropped) | DETECTED | `{e, −e}`, `h = 1`, `f = v_0 = δ_0`, `N = 0`, `t = 1/10`: the interior energy is `0`, but `\|u(t, e)\| ≥ 2/25` (PROVED FRG-T) |
| G-g | RES-G | polyPairing: 1/(j + k + 2) in place of 1/(j + k + 1) | DETECTED | `S = ∅`, `candL`, `f = v_0`, `s = 1`: planted `E = 113/9 < 25`; the error at the site `2` is `5` |
| G-h | RES-G | polyPairing: 1/(j + k) in place of 1/(j + k + 1) (division by 0 at j = k = 0) | DETECTED | `S = ∅`, `candL`, `f = v_0`, `s = 1`: the only nonzero term is divided by `0`, planted `E = 0`; the error is `≥ 5` |
| G-i | RES-G | resEnergy: imaginary part in place of real part | DETECTED | `S = ∅`, `candL`, `f = v_0`, `s = 1`: planted `E = 0`; the error is `≥ 5` |
| G-j | RES-G | polyPairing: the conjugate on the second factor | NOT DETECTABLE (equivalent) | both directions compiled: the planted pairing is the conjugate of the draft one, so `E` (a real part) is unchanged; RES-D sees it (plant D-k) |
| G-v | RES-G | polyPairing: bilinear (no conjugate) | DETECTED | `S = ∅`, `candL`, `f = v_0`, `s = 1`: planted `E = Re((3 + 4i)² + (i/3)²) = −64/9`, root `0`; the error is `≥ 5` |
| G-k | RES-G | s √E in place of √(s E) | DETECTED | `S = ∅`, `candQ` (`N = 2`, residual `(1 − σ) c`), `f = v_0`, `s = 1/2`: error at the site `2` is `15/8 > (1/2) √(226/27) ≈ 1.447` |
| G-l | RES-G | √E in place of √(s E) | TRUE WEAKENING | draft → planted compiled: `√(s E) ≤ √E` for `s ∈ [0, 1]` (for `E < 0` both roots are `0`) |
| G-m | RES-G | the mismatch term ‖f − v_0‖ dropped | DETECTED | `S = ∅`, the zero candidate `T = ∅`, `N = 0`, `f = dataF`: `E = 0` and `‖f‖ = √10` |
| G-n | RES-G | IsHermitianHopping dropped | DETECTED | `d = 0`, `h(0) = −i`, `u = e^{t} δ_0`, `f = v_0 = δ_0`, `N = 0`, `t = s = 1`: `E = 1`, `‖u(1) − δ_0‖ = e − 1 > 1` |
| G-o | RES-G | u(t) in place of u(s t) | DETECTED | `d = 0`, `h(0) = 1`, `t = 1`, `f = v_0 = δ_0`, `N = 0`, `s = 0`: the bound is `0`, but `\|e^{i} − 1\| > 1/2` |
| G-p | RES-G | mismatch with v_1 in place of v_0 | DETECTED | `S = ∅`, `candP` (`v_0 = 5f`, `v_1 = f`), `s = 0`: `‖f − v_1‖ = 0`, bound `0`, error at the site `2` is `4 \|2 − i\| ≥ 8` |
| G-q | RES-G | the candidate Σ v_j in place of Σ s^j v_j | DETECTED | `S = ∅`, `candL`, `f = v_0`, `s = 0`: bound `√(0 · E) = 0`, but `‖f − (v_0 + v_1)‖ ≥ 5` |
| G-r | RES-G | hypothesis 0 ≤ s dropped | DETECTED | `S = ∅`, `candL`, `f = v_0`, `s = −1`: `√(s E) = 0` (root of a negative number), the error is `≥ 5` |
| G-s | RES-G | hypothesis s ≤ 1 dropped | DETECTED | `S = ∅`, `candL`, `f = v_0`, `s = 4`: the error is `≥ 20 > √(4 · 226/9) ≈ 10.02` |
| G-t | RES-G | support hypothesis (v_j = 0 outside T) dropped | DETECTED | `{e, −e}`, `h = 1`, `T = {0}`, `v_0 = δ_0 − δ_2 − δ_{−2}`, `N = 0`, `t = 1/10`: `H v_0 = 0` on `{−1, 0, 1}`, `E = 0`, mismatch `0`, but `\|u(t, e)\| ≥ 2/25` |
| G-u | RES-G | support hypothesis only for j ≤ N | NOT DETECTABLE (equivalent) | both directions compiled: nothing in the conclusion reads `v_j` for `j > N` (apply the draft to the list cut at `N`) |
| B-a | RES-B | resBernstein: binomials exchanged, C(N,k)/C(i,k) | DETECTED | `S = ∅`, `candR` (`N = 2`), `f = v_0`: planted `b_1 = r_0 + 2 r_1 = 0`, bound `(1/2) √(226/9) ≈ 2.51`; the error at the site `2` is `15/4` |
| B-b | RES-B | division by N in place of N + 1 | DETECTED | `d = 0`, `h(0) = 1`, `t = 1`, `f = v_0 = δ_0`, `N = 0`: division by `0`, bound `0`, but `\|e^{i} − 1\| > 1/2` |
| B-c | RES-B | resBernstein: the sum over k ≤ N in place of k ≤ i | NOT DETECTABLE (equivalent) | both directions compiled: `C(i, k) = 0` for `k > i`, so the coefficients agree for `i ≤ N` |
| B-d | RES-B | resSupport: the interior T only (the exterior T + S dropped) | DETECTED | `{e, −e}`, `h = 1`, `f = v_0 = δ_0`, `N = 0`, `t = 1/10`: `b_0 = r_0` vanishes at the origin, bound `0`, but `\|u(t, e)\| ≥ 2/25` |
| B-e | RES-B | squared norms ‖b_i‖² in place of ‖b_i‖ (root dropped) | DETECTED | `S = ∅`, `candS` (`v_1 = c/10`, `N = 1`), `f = v_0`: `Σ\|b_i\|² = 113/450 ≈ 0.251` for both `i`; the error at the site `2` is `1/2` |
| B-f | RES-B | the candidate end value without v_N | DETECTED | `d = 0`, `h(0) = 1`, `t = 1`, `N = 1`, `V = 1 + s i`: `b_0 = 0`, `b_1 = 1`, bound `1/2`, but `\|e^{i} − 1\| > 1/2` |
| B-g | RES-B | IsHermitianHopping dropped | DETECTED | `d = 0`, `h(0) = −i`, `u = e^{t} δ_0`, `f = v_0 = δ_0`, `N = 0`, `t = 1`: bound `\|t\| = 1 < e − 1` |
| B-h | RES-B | the mismatch term ‖f − v_0‖ dropped | DETECTED | `S = ∅`, the zero candidate `T = ∅`, `N = 0`, `f = dataF`: bound `0` and `‖f‖ = √10` |
| D-a | RES-D | the pairing term added in place of subtracted | DETECTED | `S = ∅`, `M = 0` (radius `0`), `N = 2`, `candR`, `dualW`, `dataG`: `2 − 4i` against `(33/4 − 13i/2) + (2 + i) + (33/4 − 3i/2)` |
| D-b | RES-D | the mismatch term paired with g = Σ w_j in place of w_0 | DETECTED | `d = 0`, `h(0) = 1`, `t = 1`, datum `i δ_0`, zero candidate, `W = 1 + s i` (`M = 1`): defect `\|(1 − i) i (e^{i} − 1)\| > 1 > √(1/3)` |
| D-c | RES-D | the conjugate on u in place of g in ⟨g, u(t)⟩ | DETECTED | the same data: `\|(1 + i) conj(e^{i} i) − i\| > 1 > √(1/3)` |
| D-d | RES-D | polyPairing: the ranges of j and k exchanged (j ≤ N, k ≤ M) | DETECTED | `S = ∅`, `M = 0`, `N = 2`, `candR`, `dualW`, `dataG`: the planted pairing is `47/4 − i` (it reads `w_1`), the draft one `33/4 − 3i/2`; radius `0` |
| D-e | RES-D | √E in place of √(E/2) in the radius | TRUE WEAKENING | draft → planted compiled: `√(E/2) ≤ √E` (for `E < 0` both roots are `0`) |
| D-f | RES-D | D in place of √D in the radius | DETECTED | `S = ∅`, `M = 1`, `N = 0`, `candL`, `dualW`, `dataG`: defect `\|i/2\| = 1/2`, planted radius `D ‖f − v_0‖ = 13/36` |
| D-g | RES-D | the mismatch term ⟨w_0, f − v_0⟩ dropped from the centre | DETECTED | `S = ∅`, `M = 0` (radius `0`), `N = 2`, `candR`, `dualW`, `dataG`: the dropped term is `2 + i ≠ 0` |
| D-h | RES-D | IsHermitianHopping dropped | DETECTED | `d = 0`, `h(0) = −i`, `t = 2`, `f = v_0 = w_0 = δ_0`, `N = M = 0`: centre `3`, radius `2√2`, `e² − 3 > 4` |
| D-i | RES-D | the mismatch ‖f − v_0‖ dropped from the radius | DETECTED | `S = ∅`, `M = 1`, `N = 0`, `candL`, `dualW`, `dataG`: `E = 0`, planted radius `0`, defect `\|i/2\| = 1/2` |
| D-j | RES-D | the pairing summed over T′ only | NOT DETECTABLE (equivalent) | both directions compiled: `w_j = 0` outside `T′`, so the sum over `T′ ∪ (T ∪ (T + S))` is the sum over `T′` |
| D-k | RES-D | polyPairing: the conjugate on the second factor | DETECTED | `S = ∅`, `M = 0`, `N = 2`, `candR`, `dualW`, `dataG`: the planted pairing is `33/4 + 3i/2`, the conjugate of the draft one; radius `0` |

Equivalences and weakenings (what the drafts' sanity data cannot see):
- G-u: the support hypothesis for `j ≤ N` only gives an equivalent statement. Nothing in RES-G's conclusion reads
  `v_j` for `j > N` (`resCoeff` uses `v_{j+1}` only for `j < N`), so the draft applied to the list cut at `N` gives
  the planted copy, and the planted copy has the weaker hypothesis. The draft's hypothesis `∀ j x, x ∉ T → v j x = 0`
  therefore asks for more than it uses: a candidate whose listed entries beyond `N` do not vanish outside `T` (for
  example the uncut Taylor list `(it)^j H^j f/j!`) has to be cut at `N` first (`taylorCand` in the sanity layer does
  that). The same holds for RES-B and RES-D (`v` beyond `N`, `w` beyond `M`); only RES-G was planted.
- D-j: in RES-D the pairing over `T′` alone is equivalent to the pairing over `T′ ∪ (T ∪ (T + S))`, because every
  `w_j` vanishes outside `T′` (`polyPairing_restrict` in the witness). The union in the draft is idle.
- G-j: with the conjugate on the second factor, `polyPairing` is the complex conjugate of the draft's, so `resEnergy`
  (a real part of a pairing of the residual with itself) is unchanged and RES-G and RES-B cannot see the convention;
  RES-D does (D-k, detected).
- B-c: summing `k ≤ N` in place of `k ≤ i` in `resBernstein` changes nothing for `i ≤ N` (`C(i, k) = 0` for `k > i`).
- G-l and D-e are true weakenings (draft → planted compiled): `√E` in place of `√(s E)`, and `√E` in place of
  `√(E/2)` in RES-D's radius.

Every hypothesis and every part bites (sanity layer, unconditional, `GlobalResidualSanity.lean`):
- RES-G: `bite_gram_hermitian` (`d = 0`, `h(0) = −i`), `bite_gram_exterior` (the sites `T + S`),
  `bite_gram_support` (the support hypothesis), `bite_gram_mismatch` (`‖f − v_0‖`), `bite_gram_s_range` (`s = −1`,
  `s = 4`), `bite_gram_root` (`s √E` for `√(s E)`), `bite_gram_sharp` (any `E′ < 25` for `E = 226/9`),
  `bite_gram_time` (`u(t)` for `u(s t)`), `bite_gram_scaling` (`s^j`), `bite_gram_initial` (`v_1` for `v_0`),
  `bite_dim0` and `dim0_err_wrong` (an energy that comes out `0` or belongs to another equation).
- RES-B: `bite_bernstein_hermitian`, `bite_bernstein_sharp` (any `B < 15/4` for the bound `(3/4) √(226/9)`),
  `bite_bernstein_root` (squares for norms), `bite_dim0` (a division by `N = 0`, a candidate end value without
  `v_N`).
- RES-D: `bite_dual_hermitian`, `dual_parts_empty` (each part and sign of the centre, radius `0`),
  `dual_defect_empty` (both factors of the radius), `dual_dim0_wrong` (`w_0` in the mismatch term, the side of the
  conjugate).
The witnesses of the detected plants cite these theorems; where the plant is in a definition, the witness first
evaluates the planted definition on the datum (the value is in the table).

What was not compiled:
- The shift of the prose (item 1: `h(1) = 1`, `h(−1) = 0` on `ℤ`, `‖u(4) − δ_0‖² = I_0(8) − 1 ≈ 426.6` against
  `t² = 16`). Its solution `u(t, x) = (it)^x/x!` is not constructed in the repository: the proved enclosures
  (FRG-T, PROP-P, PROP-S, HOP-E) all assume a Hermitian hopping, and FRG-E gives existence and uniqueness without a
  formula. The Hermitian hypothesis is refuted instead on one site (`h(0) = −i`, the explicit solution `e^{t} δ_0` of
  batch PRP's `expSol`): G-n, B-g, D-h. The shift's numbers are in `resg_data.out` (row `shift`), computed in double
  precision, which is not a proof.
- A sharpness statement for the factor `1/2` under the root in RES-D's radius (it is not attained by polynomial
  candidates of the data here); D-e only records that enlarging it is a weakening.

Numeric cross-check. `resg_data.py.txt` (stdlib, double precision, run with `python3 -I`) evaluates both sides of the
planted and of the draft inequality on each witness datum; `resg_data.out` is its output. It was written before the
witnesses and agrees with the compiled values; it is not evidence by itself.

## Generator log

`SUMMARY.txt` is the verbatim generator log. It ends with the run times.

## File hashes (SHA-256)

`SHA256SUMS.txt` in this directory, written after the run by `sha256sum`.
