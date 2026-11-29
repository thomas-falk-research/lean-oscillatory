# Batch PRP: planted controls of the sanity layer (docs/lessons.md, rules 8 and 9)

Written by the PRP sanity agent on 2026-11-29, against the DRAFT statements (not frozen). Generator run
2026-11-29T10:47:22Z to 2026-11-29T11:05:04Z UTC, exit code 0. The draft statement text was not changed:

- `OscInt/Statements/FiniteRangePropagation.lean`, SHA-256 482be4bee44bb7fa83c554f320c035653c56414321d9d064d56ce7ebfa3ca157
  at the start of this work (2026-11-29T10:00:06Z) and at its end (2026-11-29T11:06:18Z). This is identical to the copy
  `stmt/FiniteRangePropagation.lean` from which the generator reads the statement text. The module itself is the
  repository's built `.olean` (built 09:51Z, after the source's last change at 09:50Z). The repository HEAD is not
  recorded, because the brief forbids every git command (the brief names commit 5529641).
- Sanity layer `src/OscInt/Front/FiniteRangePropagationSanity.lean` (module `OscInt.Front.FiniteRangePropagationSanity`,
  namespace `OscInt.API.FiniteRangePropagationSanity`, 78 theorems and 10 definitions), SHA-256
  d456c78a7648b9fe688ae0f334064eda498dc8a684576c3f4112a923d60f9d76. Guard on a scratch copy: `sanity-guard.out`
  (0 violations). `#print axioms` of all 78 theorems: `sanity-axioms.out`; all 78 use only propext,
  Classical.choice and Quot.sound (77 all three, `fin1_ext` only propext and Quot.sound).
- Generator `plants_prp.py.txt` (= `gen/plants_prp.py`), SHA-256
  78172377fa0e6196c5fe8f8eda0b85308b7e0a3aeab537b4ded0c49e108c7164.
- Data from the repository's built modules: the FRG sanity layer `OscInt.Front.FiniteRangeSanity` (`hermS1`,
  `hermH1`, `isHermitian_herm1`, `taylor_one_e`, `taylor_bounds_nontrivial`, `const_solution`, ...),
  `OscInt.Front.LatticeGroupSanity` (`delta0`), and the PROVED batch-FRG theorems `OscInt.API.finiteRangeExistsUnique`
  and `OscInt.API.finiteRangeTaylor` (`OscInt.Front.FiniteRangeFinal`).

Harness (as batch FRG): `.lake/build/lib/lean/OscInt` is mirrored into `lib/`, with symlinked files and real
directories, and placed first on `LEAN_PATH` before the repository's `lake env` path. The sanity module is compiled
with `--root=src -o lib/OscInt/Front/FiniteRangePropagationSanity.olean` (`build.sh`). Every compile ran through
`lean.sh` = `bin/leanrun nice -n 10 lake env bash -c 'LEAN_PATH=<scratch>/lib:$LEAN_PATH exec lean -DautoImplicit=false …'`
from `/home/user/lean-oscillatory` (Lean 4.35.0). One Lean process at a time; `leanrun` serialises with other agents.
Nothing in the repository was written.

Method (as batch FRG, with one change for shared definitions):
- `ok-`: an unplanted copy `P_<statement>`, followed by renamed copies of every sanity declaration whose text names
  a copied constant or an earlier copied declaration. It must compile. All 44 compile.
- A plant in a DEFINITION is a plant in every statement that uses it: the generator copies the definition, every
  definition between it and the statements, and every statement that uses it (`gaussWalk`/`gaussTaylorNum`: PROP-R
  and HOP-E; `gaussMass`: HOP-E; `hopReach`: PROP-S), and asserts that no user is left out.
- `plant-`: the same files with ONE textual mutation. Whether the copied scripts reject it is recorded (33 of 44
  rejected), but a rejection there is never counted as a detection.
- `witness-`: the planted copy plus compiled theorems, each with `#print axioms`; a witness counts only if it
  compiles and every theorem depends on a subset of propext, Classical.choice and Quot.sound.

Witness kinds:

| kind | compiled evidence | outcome |
|---|---|---|
| `not` | ¬ planted, from closed data (explicit solutions or the PROVED FRG-E/FRG-T) | DETECTED |
| `weak` | draft → planted | TRUE WEAKENING |
| `equiv` | draft → planted and planted → draft | NOT DETECTABLE (equivalent under the hypotheses) |
| `rel` | unproved PRP drafts → ¬ planted | DETECTED relative to unproved drafts only (not used) |
| `none` | no witness | NOT DETECTED (not used) |

The `not` witnesses build their solutions explicitly (`expSol h f`: `t ↦ exp(i h(0) t) • f` at `d = 0`, `S = {0}`,
every `h`, including the non-Hermitian `h(0) = −i`; constant curves for `S = ∅`) or take them from the proved
FRG-E/FRG-T (W-a, HOP-E part). No file proves, or uses a proof of, PROP-P, PROP-S, PROP-U, PROP-R or HOP-E; every
theorem about one takes it as a hypothesis.

## Outcome

44 plants: 39 DETECTED (all unconditionally; none needs an unproved draft), 4 TRUE WEAKENINGS (P-f, S-c, H-e, M-a),
1 NOT DETECTABLE because EQUIVALENT under the hypotheses (S-a). No plant is NOT DETECTED.

| plant | statement | mutation | outcome | evidence |
|---|---|---|---|---|
| P-a | PROP-P | `IsHermitianHopping` dropped | DETECTED | `d = 0`, `h(0) = −i`, `u = e^t δ₀`: `\|u(1,0)\| = e > min ‖δ₀‖ X` |
| P-b | PROP-P | Taylor centre at `−t` (6 occurrences) | DETECTED | `d = 0`, `h = 1`, `t = 1`, `N = 1`: `\|sin 1 + 1\| ≤ 1/2` |
| P-c | PROP-P | re/im swap (Re u against Im p) | DETECTED | `S = ∅`, `t = 0`: `\|1 − 0\| ≤ 0` |
| P-d | PROP-P | cap `‖f‖ ↦ ‖f‖/2` | DETECTED | `S = ∅`, `t = 0`: `1 ≤ 1/2` |
| P-e | PROP-P | cap `‖f‖ ↦ 1` | DETECTED | `S = ∅`, `f = 2δ₀`: `2 ≤ 1` |
| P-f | PROP-P | cap `min ‖f‖` dropped | TRUE WEAKENING | draft → plant |
| P-g | PROP-P | `max 0` dropped in the squared lower end | DETECTED | `d = 0`, `h = 1`, `t = 4`, `N = 0`: `(1 − 4)² ≤ 1` |
| P-h | PROP-P | radius not scaled by `‖f‖` | DETECTED | `f = 10 δ₀`, `t = 1`, `N = 0`: `\|10 cos 1 − 10\| ≤ 1`, `cos 1 ≤ 5/9` |
| P-i | PROP-P | `u(0) = f` dropped from the solution notion | DETECTED | `f = 0`, curve `e^{it} δ₀`: `1 ≤ min 0 X` |
| S-a | PROP-S | `hopReach`: `R_N + S ↦ R_N − S` | NOT DETECTABLE (equivalent) | Hermitian ⇒ `S = −S` ⇒ the two reaches agree; both directions compiled; for `S = {e}` the reaches differ (`decide`) |
| S-b | PROP-S | reach centred at `0` instead of `y` | DETECTED | `d = 1`, `S = ∅`, `y = e`: `p_0(e) = 1`, `e ∉ R_0(0)` |
| S-c | PROP-S | datum `δ_y ↦ δ_0` | TRUE WEAKENING | draft → plant compiled (translation invariance, proved FRG-E); equivalent on paper |
| S-d | PROP-S | cap `1 ↦ 1/2` | DETECTED | `S = ∅`, `m = 1`: `1 ≤ 1/2` |
| S-e | PROP-S | `IsHermitianHopping` dropped | DETECTED | `h(0) = −i`: `\|u(1,0)\| = e > 1` |
| U-a | PROP-U | term `\|s\| M_{h−g}` dropped | DETECTED | `d = 0`, `h = 1`, `g = 0`, `t = s = 1`: `\|e^i − 1\| ≤ 0` |
| U-b | PROP-U | `\|s\| ↦ \|t\|` in the second bound | DETECTED | `h = 0`, `g = 1`, `t = 0`, `s = 1`: `\|1 − e^i\| ≤ 0` |
| U-c | PROP-U | `M_{h−g} ↦ M_h − M_g` | DETECTED | `h = 1`, `g = −1`, `t = s = 1`: Im `= 2 sin 1 > 0` |
| U-d | PROP-U | first bound `2‖f‖ ↦ ‖f‖` | DETECTED | `h = g = 1`, `t = −s = π/2`: norm `2` (so `2‖f‖` is attained) |
| U-e | PROP-U | `IsHermitianHopping` of `h` dropped | DETECTED | `h(0) = −i`, `g = 0`, `t = 2`, `s = 0`: `e² − 1 > 2` |
| U-f | PROP-U | `M_h ↦ M_g` in the second bound | DETECTED | `h = 1`, `g = 0`, `t = 1`, `s = 0`: `\|e^i − 1\| ≤ 0` |
| R-a | PROP-R | denominator `N! ↦ (N+1)!` | DETECTED | `S = ∅`, `N = 1`: `1 = 1/2` |
| R-b | PROP-R | denominator `(bD)^N ↦ (bD)^{N+1}` | DETECTED | `S = ∅`, `b = 2`, `N = 0`: `1 = 1/2` |
| R-c | PROP-R | `0 < D` dropped | DETECTED | `bite_denominator`, `D = 0` |
| R-d | PROP-R | `0 < b` dropped | DETECTED | `bite_denominator`, `b = 0` |
| R-e | PROP-R | `h = c/D` on `S` dropped | DETECTED | `bite_numerators` (`h = 1`, `c = 0`): `1 + i ≠ 1` |
| R-f | PROP-R | time `a/b ↦ −a/b` | DETECTED | `d = 0`, `h = c = 1`, `N = 1`: `1 − i = 1 + i` |
| R-g | PROP-R | Taylor datum `δ_y ↦ δ_0` | DETECTED | `d = 1`, `S = ∅`, `y = x = e`: `0 = 1` |
| H-a | HOP-E | `IsHermitianHopping` dropped | DETECTED | `h(0) = −i = c/1`: `\|u(1,0)\| = e > 1` |
| H-b | HOP-E | denominator `N! ↦ (N+1)!` | DETECTED | `S = ∅`, `N = 1`: `\|1 − 1/2\| ≤ 0` |
| H-c | HOP-E | denominator `(bD)^N ↦ (bD)^{N+1}` | DETECTED | `S = ∅`, `b = 2`, `N = 0` |
| H-d | HOP-E | cap `1 ↦ 1/2` | DETECTED | `S = ∅`: `1 ≤ 1/2` |
| H-e | HOP-E | cap `min 1` dropped | TRUE WEAKENING | draft → plant |
| H-f | HOP-E | re/im swap (both rectangle sides) | DETECTED | `S = ∅`, `N = 0`: `\|1 − 0\| ≤ 0` |
| H-g | HOP-E | `max 0` dropped in the squared lower end | DETECTED | `d = 0`, `c = 1`, `t = 4`, `N = 0`: `(1 − 4)² ≤ 1` |
| H-h | HOP-E | evaluation time `a/b ↦ −a/b` | DETECTED | `d = 0`, `N = 1`: `\|−sin 1 − 1\| ≤ 1/2` |
| H-i | HOP-E | datum `δ_y ↦ δ_0` | DETECTED | `d = 1`, `S = ∅`, `y = x = e`: `\|0 − 1\| ≤ 0` |
| H-j | HOP-E | `0 < D` dropped | DETECTED | `S = ∅`, `D = 0`, `N = 1`: `P = 0`, `r = 0` |
| H-k | HOP-E | `0 < b` dropped | DETECTED | `S = ∅`, `b = 0`, `N = 1`: `P = 0`, `r = 0` |
| H-l | HOP-E | `h = c/D` on `S` dropped | DETECTED | `h = 1`, `c = 0`: `M' = 0`, `\|sin 1\| ≤ 0` |
| H-m | HOP-E | `u(0) = δ_y` dropped from the solution notion | DETECTED | `S = ∅`, curve `0`: `\|0 − 1\| ≤ 0` |
| W-a | PROP-R, HOP-E | `gaussWalk`: `x − z ↦ x + z` | DETECTED (both) | R: one-directional `S = {e}`, `c = 1 + 2i`: `(−2 + i)/6 = 0`; H: `d = 1` Hermitian data, planted centre `(10 + 5i)/60` gives `Re u(1/4, e) > 0`, the proved FRG-T gives `< 0` |
| G-a | PROP-R, HOP-E | `gaussTaylorNum`: `(ia)^k ↦ (−ia)^k` | DETECTED (both) | `d = 0`, `c = 1`, `N = 1`: `1 + i = 1 − i`; `\|sin 1 + 1\| ≤ 1/2` |
| G-b | PROP-R, HOP-E | `gaussTaylorNum`: index `bD(k+1) ↦ bDk` | DETECTED (both) | `S = ∅`, `N = 1`: `1 = 0`; `\|1 − 0\| ≤ 0` |
| M-a | HOP-E | `gaussMass`: division by `D` dropped | TRUE WEAKENING | draft → plant (larger radius, enclosures monotone in `r`) |

Equivalences recorded (a reader's worry that the drafts cannot see):
- S-a: the orientation of `hopReach` is invisible to PROP-S, which assumes `IsHermitianHopping` (so `S = −S`). The
  draft orientation `R_N + S` is the support of `H^k δ_y` for `(Hg)(x) = Σ h(z) g(x − z)`; it matters only if
  `hopReach` is used with a non-symmetric `S` outside PROP-S.
- S-c: PROP-S's bound clause is uniform in `x` and translation invariant, so moving the solution's datum to `δ_0` while
  keeping `p_N` and `R_N` at `y` leaves a true statement.

Every hypothesis of every statement bites (sanity layer, unconditional): `bite_hermitian_cap` (PROP-P, PROP-S, HOP-E),
`bite_hermitian_lipschitz` (PROP-U), `bite_denominator` (`0 < D`, `0 < b`), `bite_solution_const` and
`bite_solution_datum` (the solution notion), `bite_numerators` (`h = c/D` on `S`); the plants P-a, S-e, U-e, H-a,
R-c, R-d, R-e, H-j, H-k, H-l, P-i, H-m confirm them inside the statements.

## Generator log

`SUMMARY.txt` is the verbatim generator log. It ends with the run times.

## File hashes (SHA-256)

`SHA256SUMS.txt` in this directory, written after the run by `sha256sum`.
