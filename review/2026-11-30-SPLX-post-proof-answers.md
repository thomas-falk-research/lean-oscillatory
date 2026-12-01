<!--
SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>

SPDX-License-Identifier: CC-BY-4.0
-->

# Batch SPLX: answers to the post-proof reviews (2026-11-30, session 20)

Written by the lead, in the lead's words (lessons 46). Three referees from fresh contexts, all of the lead's model
family, reviewed the proofs of batch SPLX on the commit 51a70ec (`git show` only; nothing under `review/`,
`docs/progress/`, `docs/replay/` or the planted controls), each in its own scratch directory, with read-only Lean
probes allowed (no replay ran meanwhile). Referee A (fidelity; brief 2dca9195…a404) 05:49:40Z–06:00:01Z; referee B
(soundness; brief 9ecf9077…276c) 05:49:39Z–06:00:45Z; referee C (adversarial; brief 3c0a440c…ca09)
05:49:40Z–06:04:03Z (their own records; each recomputed its brief's digest). None wrote in the repository; the tree
was frozen while they ran (HEAD 51a70ec, clean).

**Outcome: SPLX-M, SPLX-V, SPLX-K and SPLX-B FAITHFUL (A); every part and the assembly SOUND (B); no failing regime
found (C). No BLOCKER, no MAJOR. Seven MINOR and fifteen NIT, all against the records or the numeric scripts, none
against a statement or a proof.**

Evidence the referees produced, in brief. A: the four theorems' types equal the frozen constants (expression
equality, in the built tree and after re-elaborating the six proof modules from their git blobs); `#print axioms` of
the four theorems and the six parts: `propext`, `Classical.choice`, `Quot.sound`; the frozen definitions re-elaborated
from source equal the built ones; the challenge names match `comparator-SPLX.json`. B: an exact-fraction mirror of the
Lean rational evaluators (each polynomial computed two ways), equal to 18 values obtained from Lean by `#eval`; the
kernel-decided inequalities recomputed (thinnest absolute margins: the value cell, about 2.65·10⁻¹⁵ in norm; X4 at
`b`, where the centre of `G₁(b)` is 13 times its radius); a 60-digit check that the true `κ₊`, `κ₁`, `κ₂` lie inside
the Lean radii at `a`, `b`, `c` and `13/8`. C: κ to 60 digits and more by three independent methods (a pure-integer
series with π by Machin's formula, Fresnel functions, quadrature; agreeing to between 10⁻⁶² and 10⁻⁸⁹), every bracket
consistent with it (`x* − a ≈ 6.812·10⁻¹³`, `b − x* ≈ 4.637·10⁻¹⁴`, `U − |κ(x*)| ≈ 2.653·10⁻¹⁵`,
`|κ(x*)| − L₋ ≈ 7.347·10⁻¹⁵`), a scan of `(0, 60]` (287 local maxima; the second largest 0.64282 at 3.809), the value
cell's sharpness (it passes at `U − 2.65·10⁻¹⁵` and fails at `U − 2.70·10⁻¹⁵`), and scratch Lean probes of
`|κ| ≤ U − 10⁻¹⁵`, SPLX-V ⇒ SPLX-B and the window of the best constant.

| ID | Severity | Finding (lead's words) | Answer |
|---|---|---|---|
| A-1, B2, C-M2 | MINOR (A-1, C-M2), NIT (B2) | Clarification SPLX-a (1) still says only one implication is compiled; since the proofs SPLX-M ⇒ SPLX-B and SPLX-V ⇒ SPLX-K are compiled and are the proofs of record. It also omits SPL-N part N10 from the dependencies of SPLX-B. It claims less than the evidence. | Accepted: clarification SPLX-b, dated, states both compiled implications with their inputs (N10 included) and that SPLX-V ⇒ SPLX-B is still not compiled in the tree. |
| A-2, B5, C-M4 | MINOR (A-2, C-M4), NIT (B5) | The STATUS rows say "axiom-checked by the lead", but the commit message of 51a70ec says the full axiom audit had not yet run; no record the referees could read shows an axiom check. True in substance (their own `#print axioms`). | Accepted. The lead's `#print axioms` of the four theorems (on the scratch chain at 05:33, and on the built tree after the reviews) and the full axiom audit of the push gate of 51a70ec (3613 of 3613 theorems clean, run before the push) are now recorded in the session log, and the rows cite them. |
| B1, C-N6 | MINOR (B1), NIT (C-N6) | The controls of `numerics/review/splx_exact_checks.py` perturb thresholds and bracket positions, never the encoding: B injected encoding faults one at a time (fewer series terms with the 32-term radius, a smaller Taylor radius, the `√π` half-width dropped, sign flips in high-order terms) and 62 of them still pass every Boolean check; the control "value cell at U − 10⁻¹⁴" discriminates weakly. The Lean proof is unaffected. | Accepted as a limit of that script, which is a pre-freeze feasibility check, not evidence; the route now says so. The script is not edited (it is the record of a run, hashed in its output). In Lean, `OscInt/Front/StationaryLeadingExtremumCorollaries.lean` adds a sharp control: the value cell passes at `U − 10⁻¹⁵` and is decided `false` at `U − 27·10⁻¹⁶`. |
| C-M1 | MINOR | The CHANGELOG states "U is an upper bound of the best constant, not the best constant" as a fact among proved entries, but no Lean statement excluded `\|κ(x*)\| = U` (SPLX-V's bound is ≤); the STATUS row of SPLX-K lacks the caveat. | Accepted, and made machine-checked instead of relabelled: the non-pinned corollary `OscInt.SPLXAux.splx_kernel_le_U_sub` proves `\|κ\| ≤ U − 10⁻¹⁵` on the real line (one more kernel-decided value cell), and the CHANGELOG and the STATUS row cite it. |
| C-M3 | MINOR | The registered test `numerics/review/splx_checks.py` builds its constants at mpmath's default 15 digits, not 60: `L_` is low by 4.19·10⁻¹⁷, so the recorded margin "7.39e-15" is against the rounded constant (true 7.347·10⁻¹⁵), and the criteria "> 10⁻¹⁶" had about twice, not many times, the resolution of the constants. No verdict changes. | Accepted; a defect of the lead's script. Reproduced by the lead (7.388·10⁻¹⁵ against the 15-digit constant). A dated erratum is appended to `docs/prereg/2026-11-30-SPLX.md`; the script and its result file stay as run (rule 16). |
| A-3, B3 | NIT | The route's X6 paragraph names `HasDerivAt.norm_sq` and "from N4", but the proof differentiates the real and imaginary parts on all of ℝ; three listed names are used by no module; X3 says "explicit primitive" where the proof uses `integral_pow`. | Accepted; route revised (section 4 of `docs/proof-SPLX.md`). |
| A-4, C-N3 | NIT | The blueprint's header and the docstrings of `splxK1`, `splxK2` (and of the X6 module) call κ₁, κ₂ the derivatives "of SPL-N N4", whose proposition is existential. | Accepted; the docstrings now say they are its witnesses and that the parts prove the derivatives. |
| A-5 | NIT | The route rounds the enclosure of `G₁(a)` inward (`[4.07, 4.11]·10⁻¹³`; exact `[4.0663, 4.1088]·10⁻¹³`). | Accepted; now `[4.06, 4.11]·10⁻¹³`. The pre-proof answers, stamped, keep their wording. |
| A-6 | NIT | The CHANGELOG omits N10 from SPLX-B's dependencies. | Accepted; added. |
| A-7, B4 | NIT | `splxD_hasDerivAt_K1` (X6) and `splxE_hasDerivAt_K1` (X4/X5) prove the same lemma twice. | Noted; not changed (two agents' parts, each self-contained; no effect on any claim). |
| C-N1 | NIT | The STATUS row of SPLX-M says "from parts X1–X6"; the assembly of SPLX-M uses X1 and X3–X6 (not X2) and SPL-N parts the row did not name. | Accepted; the row now lists X1, X3–X6 and the SPL-N parts. |
| C-N2 | NIT | The STATUS row says "κ has exactly two maximisers"; κ is complex-valued. | Accepted; "\|κ\| … has exactly two maximisers". |
| C-N4 | NIT | Clarification SPLX-a (3) says the window needs SPLX-B with SPLX-V; with SPL-S, SPL-A and N10, SPLX-V alone gives it; the window is not a compiled theorem. | Accepted: clarification SPLX-b corrects the wording, and `OscInt.SPLXAux.splx_bestConstant_window` compiles the window `(L₋, U − 10⁻¹⁵]`. |
| C-N5 | NIT | The README's Released row counts 86 + 29 = 115 and leaves out the 4 statements of SPLX. | Accepted; the row now says that the 4 of batch SPLX are on the development branch only. |

These answers change no statement. The two corollaries and the control are added after the reviews; they are
non-pinned theorems that follow from the proved statements and one further kernel-decided cell, and they enter the
replay of the commit that holds them. The referees are instances of the lead's model family, not humans or other model
families; the owner's policy asks for human specialist review before any novelty claim, and none is made.
