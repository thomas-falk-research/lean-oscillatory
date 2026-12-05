<!--
SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>

SPDX-License-Identifier: CC-BY-4.0
-->

# Batch SIM: answers to the blind pre-proof review (session 22, 2026-12-04)

Written by the lead, in the lead's words (rule 19, lessons 46). The referees' reports and briefs are not reproduced
here and are kept outside the tree. Subject: the frozen file `OscInt/Statements/SimEntry.lean` (SHA-256
7f7e2089…cd7a), stamp `stamps/20261204T143951Z-b0ce22d0ae83` on b0ce22d, pins commit eb2013e, read against the prose
of `docs/statements.md`, "Batch SIM". No Lean proof of SIM-ENTRY-2 or SIM-ENTRY-8 exists, in the tree or in scratch.
The implication SIM-ENTRY-8 ⇒ SIM-ENTRY-2 was compiled in the sanity layer before the freeze, and the prose discloses
this.

## Provenance

- Both referees are fresh-context agents of the lead's model family. They are not humans and not another model family
  (owner decision record `docs/decisions/2026-12-04-session22-owner-instruction.md`).
- Each worked in its own detached checkout of eb2013e, kept outside the tree. Each also had a file of the two
  statements as printed by Lean at the pin, with numeric types and coercions shown. Each was told to read the prose,
  the statement file, the frozen definitions it reuses, the sanity layer and the plant record. Each was told to run no
  Lean and to prove neither statement nor any lemma towards one (rule 3). Neither saw the research packet, the
  registration or the other referee's report.
- Referee A had the fidelity brief and referee B the adversarial-numerics brief. Both were launched at 14:41:24Z on
  eb2013e. Run times from the session's task records: referee A 350.7 s (16 tool calls), referee B 265.9 s (17 tool
  calls).
- While they ran, the main checkout was not changed (HEAD eb2013e, clean). A push gate ran on it read-only and failed
  (see the session log).
- Interpreters: Python 3.13.18. Referee A had no virtual environment in its directory, so its scripts ran with the
  interpreter's installed `mpmath` 1.3.0. Referee B installed `mpmath` 1.4.1 in its own virtual environment. Everything
  else was the standard library and exact rationals.

## Verdicts

| Statement | Referee A (fidelity) | Referee B (truth, numerical refutation) |
|---|---|---|
| SIM-ENTRY-2 | FAITHFUL; true | TRUE; every endpoint recomputed exactly |
| SIM-ENTRY-8 | FAITHFUL; true | TRUE; every endpoint recomputed exactly |

Neither referee raised a BLOCKER. Referee B rated one finding MAJOR (item 1). It concerns the prose's disclosure, not
the Lean text. Both verdicts are "proceed to proof".

## What the referees computed

- Each re-derived every endpoint from its own literal transcription of the frozen `gaussWalk`, `gaussTaylorNum`,
  `gaussMass` and `hopRadius`. Both got `A₂(+1) = 20i` and `A₈(+1) = 401187357200 i`, the centres `i/10` and
  `143281199 i/1440000000`, the mass `2` and the radii `1/750` and `1/708750000000`. Every literal and both widths agree
  exactly.
- Each also computed the true value without the Taylor polynomial: an exact-rational Bessel bracket of `J₁(1/5)` (width
  `5·10⁻⁴⁰` for A and `5·10⁻²⁴` for B), a matrix exponential on a truncated chain, Fourier quadrature (B), `besselj`,
  and an exact order-40 Taylor sum with its remainder (A). All agree on `u(1/10, +1) = 0.09950083263923599539792…·i`.
- Slack of the true value inside the statements:
  - SIM-ENTRY-2: `8.3·10⁻⁴` on the imaginary part; `1.7·10⁻⁴` and `3.7·10⁻⁴` on the two probability ends.
  - SIM-ENTRY-8: `1.06·10⁻¹²` on the imaginary part; `3.5·10⁻¹³` and `2.1·10⁻¹³` on the two probability ends.
- Planted variants are caught. With the radius index `N + 2` in place of `N + 1`, both statements are false, and so is
  `|u|` in place of `|u|²`. The nesting SIM-ENTRY-8 ⇒ SIM-ENTRY-2 was re-checked on all five comparisons.

## Findings and answers

Severities are as each referee gave them. The statement file, header included, is frozen and is not edited for any of
them (rule 11). Findings against the prose are answered by the dated clarification in `docs/statements.md` ("Batch
SIM", "Clarifications of 2026-12-04").

| # | From | Severity | Finding, in the lead's words | Answer |
|---|---|---|---|---|
| 1 | B (MAJOR), A (MINOR) | MAJOR | The prose names two blind spots, the detector `−1` and the stencil `{+1}`. It leaves the impression that these are the only ones. In fact each statement constrains the model only through the single number `u(1/10, +1)`, to within `±r`. At the width of SIM-ENTRY-2 that is essentially `i t h(+1)`. Backward hoppings over a wide interval (Hermitian or not), one-directional stencils, extra offsets, a small on-site term, a datum change three or more hops from the detector and a window of times all keep SIM-ENTRY-2 true. SIM-ENTRY-8 cannot see changes eight or more hops away. | Accepted. The lead re-checked the referees' examples with an independent exact Taylor computation and a tail bound (scratch). All were confirmed, and the clarification states the intervals and examples the lead obtained: `β` from about `−2.655` to `2.679`, times from about `0.09915` to `0.10186`, and `δ₀ + δ₉` blind against `δ₀ + δ₈` caught for SIM-ENTRY-8. The statements are claimed as exactly one enclosed amplitude and no more. No statement changes. The plant record's own verdicts were correct; its summary sentence "no data can refute" applies to the detector `−1` only, and the record is not edited. |
| 2 | A, B | MINOR | Two docstrings of `OscInt/Front/SimEntrySanity.lean` say the constant curve violates "both probability clauses". Its value `0` satisfies the upper clause. The theorems prove only the imaginary-part clause and the lower clause. | Accepted. Both docstrings are corrected (the module header and `const_violates_two`). The theorems are unchanged. |
| 3 | B | NOTE | The probability clauses add almost nothing: the lower end is exactly `(\|P\| − r)²` and follows from the imaginary-part clause. The upper end only trims the corner of the rectangle. | Accepted and said in the clarification. The clauses are kept as the form in which users read the claim. |
| 4 | A, B | NOTE | Header wording: "the times `t = 1/10`" (one time). "Nothing else of the repository" omits `LatticeL2` (batch LS) and the import of `FiniteRangePropagation`, none of whose definitions are used. | Accepted as wording slips of the frozen header, which cannot change. They are noted in the clarification. |
| 5 | A | NOTE | At `N = 8`, `decide` on `gaussTaylorNum` involves numbers near `4·10¹²`, and the template `pm_one` went only to `N = 6` with `b = 1`. The kernel cost may be higher. | Noted for the route. The fallback is the one the packet and the route draft name: small `decide` lemmas for the walk values on the reachable sites, never `native_decide`. |

Both referees also confirmed:
- The four auxiliary objects match the prose: the offset set, the operator `g(x − 1) + g(x + 1)`, the datum
  `lp.single 2 0 1`, and the real time `1/10`.
- The sign convention `u′ = i H u` is the one the prose states.
- The dropped modulus clauses and the dropped `max 0`/`min 1` of HOP-E are harmless, because `|P| − r > 0` and
  `|P| + r < 1`.
- No sanity theorem can serve as a proof of either statement.
- The prior-art citation is accurate.

## Outcome

Both statements stand as frozen. The proof is an instance of HOP-E at `N = 2` and `N = 8`, followed by exact
arithmetic. If SIM-ENTRY-8 is proved, SIM-ENTRY-2 follows by the compiled implication, but both will be proved
directly. Next comes the stamp of these answers, then the route and blueprint with a route referee, then the proofs.
