# Batch FRG: owed plants (pre-proof referee findings A2 and A3)

Written by the FRG owed-plants agent on 2026-11-29. They answer findings A2 and A3 of
`review/2026-11-29-FRG-preproof-answers.md`, which were accepted as owed plants. The layout and method follow
`docs/replay/plants/2026-11-29-FRG/`. The generator run went from 2026-11-29T04:00:10Z to 04:01:02Z UTC, with exit
code 0. That run is the one recorded here. Earlier trial runs went to a separate scratch directory.

What the run read:
- The repository at HEAD dea3bd8. The agent did not run git, so the HEAD comes from the brief. It wrote nothing into
  the repository and did not run make or lake build.
- The statement file `OscInt/Statements/FiniteRange.lean`, which is frozen. Its SHA-256 is
  8f044e194f754390582755bd4daa0d84577a49f159d7be0872edf89d21156067, the same as in the FRG plant record. The
  generator reads the statement text from a byte copy, `stmt/FiniteRange.lean`.
- The sanity layer `OscInt/Front/FiniteRangeSanity.lean`, SHA-256
  47f0f327d5a7498883664877e9b5f8c57e97fcc841855408220a3d5389913417. This is the same file as before. Files import it
  from the repository's built `.olean` in `.lake/build`. That `.olean` was built at 01:59Z, after the statement
  `.olean` (01:07Z). No scratch library was used.
- The proved theorems `OscInt.API.finiteRange{ExistsUnique,Norm,Taylor,Kernel}` in
  `OscInt/Front/FiniteRangeFinal.lean`, SHA-256 a05c18a563706bf894a0a65cc161076ec07dc67897c5a4b7c7a966a511e9a879.
  Its source dates from 03:41:22Z and its `.olean` from 03:42:00Z. Only the witness files import it, and the brief
  allows them to use the proved theorems.

The generator is `plants_frg_owed.py.txt`. Its helper code is that of `plants_frg.py.txt`, with three changes:
1. The sanity module is imported from the repository build.
2. Witness files also import `OscInt.Front.FiniteRangeFinal`.
3. A word-boundary textual guard of the CONTRIBUTING.md hard rules (no `sorry`, `axiom`, `native_decide`, …) runs on
   every witness text.

Every compile went through `lean.sh`, which runs `bin/leanrun nice -n 10 lake env lean -DautoImplicit=false <file>`
from `/home/user/lean-oscillatory` (Lean 4.35.0). This agent ran one Lean process at a time. Every witness theorem
has a `#print axioms`, and the generator checks that each one depends only on a subset of propext, Classical.choice
and Quot.sound. All 32 witness theorems use exactly those three.

Each plant has three files, as in the FRG record:
- `ok-`: an unplanted copy of the statements, plus renamed copies of every sanity declaration through them. It must
  compile.
- `plant-`: the same file with ONE textual mutation. It is recorded, but a rejection is never counted as a detection.
- `witness-`: the planted copy plus compiled theorems.

**Copy sets.** The brief named the copies "IsFiniteRangeSolution, FRG-T and FRG-N" for A2-a and "hopApply,
IsFiniteRangeSolution and FRG-K" for A3. Those sets were not closed, and the unplanted `ok-A2-a` copy failed with
them, in a trial run:
- The sanity copies through `IsFiniteRangeSolution` (for example `kernel_empty`) also pass solutions to the
  uncopied FRG-E and FRG-K.
- So A2-a copies `IsFiniteRangeSolution` together with all four statements.
- A3 copies `hopApply`, `IsFiniteRangeSolution` and all four statements.

The mutation is still one textual change in the definition. The statements are "planted" only through the definition
they use (see the `diff ok- plant-` output: one changed line). The copies the brief named are all among them.

## Outcome

4 owed plants, all DETECTED, each by an unconditional compiled witness of ¬ planted. Some witnesses use the proved
theorems. All 4 unplanted copies compile. The copied scripts reject all 4 planted copies, which is script-only
evidence and is not counted.

| plant | mutation | outcome | evidence |
|---|---|---|---|
| A2-a | `IsFiniteRangeSolution`: `Complex.I * hopApply` ↦ `-Complex.I * hopApply` (u′ = −iHu), seen by FRG-E/N/T/K | DETECTED (FRG-T and FRG-K) | `d = 0`, `S = {0}`, `h(0) = 1`, the planted solution `e^{−it} δ₀` (`w_negSolution`), `N = 1`, `t = 1`: the plant claims `\|e^{−i} − 1 − i\| ≤ 1/2`, but the imaginary part is `−(1 + sin 1)` and `sin 1 > 5/6`. FRG-K: the plant claims `e^{−i} = G(1,0) = e^{i}`. |
| A2-a | (same mutation) planted FRG-E, FRG-N | TRUE (relabelling `h ↦ −h`) | compiled `witness_A2_a_E_true`, `witness_A2_a_N_true` from the proved FRG-E and FRG-N: a planted solution for `h` is a draft solution for `−h` (`w_negSol`), and `−h` is Hermitian when `h` is |
| A2-b | FRG-T: `(Complex.I * t) ^ k` ↦ `(-Complex.I * t) ^ k` | DETECTED | `d = 0`, `h(0) = 1`, `u = e^{it} δ₀`, `N = 1`, `t = 1`: the plant claims `\|e^{i} − 1 + i\| ≤ 1/2`, but the imaginary part is `sin 1 + 1` |
| A2-c | FRG-T: `^[k]` ↦ `^[k+1]` | DETECTED | `d = 0`, `h(0) = 2` (Hermitian), `u = e^{2it} δ₀`, `N = 0`, `t = 0`: the plant claims `\|1 − 2\| ≤ 0` |
| A3 | `hopApply`: `g (x - z)` ↦ `g (x + z)`, seen by FRG-E/N/T/K | DETECTED (FRG-K) | `d = 1`, `hermS1`, `hermH1` (`h(±e) = (1 ± 2i)/3`, so `P(−k) ≠ P(k)`), datum `δ₀`. The proved FRG-E gives the draft solution `u` for `z ↦ h(−z)`, which is a planted solution for `h` (`w_relSol`, using `S = −S`), and the draft solution `v` for `h`. The plant and the proved FRG-K give `u(t,x) = Σ G_h(t, x−y) δ₀(y) = v(t,x)`, so `u = v`. Then the derivatives at `t = 0` agree at `e` (`HasDerivAt.unique`): `i h(−e) = i h(e)`. Real parts `2/3 ≠ −2/3`. |
| A3 | (same mutation) planted FRG-E, FRG-N, FRG-T | TRUE (relabelling `h̃(z) = h(−z)`) | compiled `witness_A3_E_true` (any `S`, through `−S` = `S.image (−·)` and `w_relHopE`), `witness_A3_N_true`, `witness_A3_T_true` (same operator by `w_relHop`, same mass `hopMass`), all from the proved theorems |

Remarks:
- **A2-a.** The mutation is DETECTED. The referee's prediction (d = 0, h(0) = 1, N = 1) holds at `t = 1`. Under the
  planted notion, FRG-E and FRG-N are true relabellings, so neither statement could see the sign. FRG-T and FRG-K
  do see it.
- **A2-b and A2-c.** Both are refuted from explicit one-site data. The proved theorems are not needed.
- **A3.** As the referee said, only FRG-K sees the mutation. In the record, FRG-E, FRG-N and FRG-T under the planted
  `hopApply` are compiled as TRUE: relabellings, not weakenings or strengthenings.
  - The FRG-K witness is unconditional. It uses the proved FRG-E and FRG-K, so it upgrades the reasoning of K-d, which
    was "relative to the drafts", to a proof that relies only on proved theorems. It does not need FRG-T. Where K-d
    compared Taylor approximations, it compares derivatives at `t = 0`.
  - The witness also covers finding A4's `z`-orientation: the relabelling `z ↦ −z` in `hopApply` is equivalent to
    flipping `z·k` in `P`.
- **What these witnesses are not.** They refute planted copies, and they use the proved theorems as data. They are
  not part of the proof of any FRG statement.

## Generator log

`SUMMARY.txt` is the verbatim generator log. It ends with the run times. Per-file compile times: ok- 3.8–4.8 s,
plant- 4.0–4.9 s, witness- 4.0–4.6 s. 12 compiles in total.

## File hashes (SHA-256)

`SHA256SUMS.txt` in this directory, written after the run by `sha256sum`.
