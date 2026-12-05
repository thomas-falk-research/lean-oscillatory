<!--
SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>

SPDX-License-Identifier: CC-BY-4.0
-->

# Session 23 intake of research revision 5: capabilities, reconciliation and proposed sequence

Written by the lead, in the lead's words (rule 19), under the owner instruction
`docs/decisions/2026-12-05-session23-owner-instruction.md` and the owner decision
`docs/decisions/2026-12-05-session23-reconciliation-authorisation.md` (point 3). The packet, its receipts and every
brief stay outside the repository. A fresh-context agent checked, name by name, the identifiers that the packet cites as
existing against f13cf78; the lead re-checked the findings this record relies on and corrected one of them (section 3).
The convention finding is a separate record: `review/2026-12-05-session23-convention-answers.md`.

## 1. Intake

The compact transport derivative is verified:
- its digest and size equal the transport receipt's;
- a safe fresh extraction gives the counts the receipt states;
- `sha256sum -c MANIFEST.sha256` passes for 408 of 408 entries, and the files on disk are exactly the ones it lists;
- every one of the 399 members that the transport map calls byte-identical matches its SHA-256 and length.

The packet's 16 replays reproduce byte for byte (session log, rows of 13:40:25 to 13:42:28).

The exact original archive was not recovered, because its two recovery volumes were not supplied. The same holds for the
session-22 continuity archives, revisions 2 and 3. Ledger row INTAKE-23 is therefore PARTLY DONE. A pass of the compact
manifest is not an intake of the original.

## 2. What the repository has, by class (at f13cf78)

| Class | Items relevant to the packet | Evidence |
|---|---|---|
| Machine-checked statements | HOP-E (`OscInt.API.hopEntry`); FRG-E, FRG-T; PROP-P, PROP-S, PROP-R, PROP-U; SPLIT-T (`splitWalk`); RES-M (`splitMoment`); CHEB; CONE; SIM-ENTRY-2 and SIM-ENTRY-8 (`simEntryTwo`, `simEntryEight`) | `docs/STATUS.md` rows with replay records; 136 statements |
| Proved supporting lemmas (not registered claims) | the pairing induction of `OscInt/Front/SplitTaylorMoment.lean`; sanity-layer instances of HOP-E on the chain (`ChebPropagationSanity.pm_eighth`, `pm_one`) | compiled modules of the replay |
| Checker kinds that answer CERTIFIED (both checkers, development version 0.5.0: in this repository only, not released or published) | `lattice-envelope` (cites LS-D), `lattice-population` (LS-K), `vdc-hypothesis` (S1.k), and the theorem-free `bessel-j`. Under the default contract (0.1 with its 0.2 amendments) all four can be CERTIFIED. Under the opt-in contract 0.3 only `bessel-j` can, because no acceptance manifest is in force | `python/oscint_cert/cert.py`, table `KINDS`; `docs/consumer/README.md`, status block and the table of measured outcomes |
| Development implementations (no verdict, or a gated kind) | the kind `hop-entry`: implemented, its statement HOP-E proved, gated in both checkers under both contracts (`GATED`, `HOP_ENTRY_ACTIVATED = False`); its radius is HOP-E's L1 radius (`python/oscint_cert/hop.py`, `centre_and_radius`), and outside the envelope the target-cone centre recurrence (ADOPT-R22, commit 6c74346, both checkers); the exact workflow `InfiniteStencil`, `EntryRequest`, `prepare_entry`, `execute_entry`; the split half-depth centre (SPLIT-E, Python and Rust, identical results); the residual evaluator (RES-E); the trajectory calculator (ADAPT-TRAJ, never CERTIFIED) | ledger rows RES-E, ADAPT-TRAJ (current), SPLIT-E and ADOPT-R22 (session 20); contract 0.3, section 8 |
| Unfrozen drafts | RES-G (draft v3; not in this tree, on a work-in-progress branch); LCOMP (uncompiled Lean draft); PCW (paper level, `experiments/pcw/`: `check_comparison`, `repair`, `goal_correction`) | ledger rows RES-G, LCOMP, PCW |
| Research-only (packet), no repository presence | GOAL-PCW, GOAL-Q, RED-GRAM, the adaptive portfolio, SPEC-INERTIA, TENSOR-LIFT, ROB-SENS/INV, OPEN-BLOCH; the packet's piecewise dual-weighted certificate and quadratic correction; one-qubit Bloch contraction | the packet only |

## 3. Corrections to the packet's picture of the repository

1. **"First deliver the existing user-specific HOP-E/SIM closed theorem."** The repository already has the concrete
   chain instances SIM-ENTRY-2 and SIM-ENTRY-8. They give an exact model, existence and uniqueness of the solution, the
   infinite lattice, and rational endpoints, and they are machine-checked and merged. Their convention, `u′ = i H u`
   with `h(±1) = 1`, is the physical tight-binding chain with `h_phys(±1) = −1` (convention finding, control T4).

   What the packet asks for next is a new instance for a model that a user requests. That is a new statement batch.
   It needs the owner's explicit authorisation and the exact request (ledger row USER-SIM). Every prerequisite exists:
   HOP-E and FRG-E are proved, the SIM batch is the pattern, and the development workflow exists.
2. **"Existing RES-G/GOAL infrastructure."** RES-G is an unfrozen draft that is not in this tree. GOAL has no
   repository presence; it is research only.
3. **"Balanced-moment infrastructure."** The checking agent reported it absent; the lead corrects that.
   - RES-M (`OscInt.API.splitMoment`, statement in `OscInt/Statements/SplitTaylor.lean`) states, for the unit datum
     `δ_y`, the Taylor polynomial `p = hopTaylor … (N + M + 1)` of degree `N + M + 1`, every real `t`, all `N, M ≥ 0` and every
     site `x`:
     `|u(t, x) − p(x)| ≤ |t|^{N+M+2}/(N+M+2)! · ‖H^{N+1} δ_y‖ ‖H^{M+1} δ_x‖`.
   - The packet's balanced spectral-moment remainder, `|u − P| ≤ |t|^m/m! · ‖H^s δ_x‖ ‖H^{m−s} δ_y‖`, is this
     statement with `m = N + M + 2` and `s = M + 1`. So it covers every `m ≥ 2` and `1 ≤ s ≤ m − 1`, for unit data
     only. The packet's `P` is its Taylor polynomial in the physical convention; it must be translated (`H = −H_phys`,
     convention finding) before it is compared with the repository's `p`. The moment norms are unchanged by the
     translation.
   - The split half-depth centre is implemented as an identical-result development backend.
   - No development checker computes the moment radius: `hop.py` computes the L1 radius of HOP-E only. No certificate
     kind uses the moment radius.

   So the mathematics is PROVEN, and its implementation is absent.
4. **Acceptance chain R14 → M → C.** ACCEPT-M had no row in the session-21 or session-22 ledger. It appeared only as a
   dependency of ACCEPT-C and HOPE-ACT. The session-23 ledger restores it (ledger continuity, owner decision point 1).
5. **Stale states in the packet:**
   - G0-CI-22 is DONE;
   - SIM is machine-checked;
   - `main` is f13cf78;
   - RES-PARITY and ADOPT-P0 are DONE;
   - FRG C-1 was decided on 2026-12-02 (ledger OWNER-OPEN).

   Coverage names that look like ledger ids but are not: about twenty rows of the inherited coverage table (for example
   LDT, DTC, BTR, LIN-DUAL, NOVELTY). They are research handles and stay so.
6. **Minor.**
   - `pcw.verify` does not exist; the functions are named in the table above.
   - The packet cites the blob of `tools/release_pins.py` with a malformed identifier.
   - The packet's convention is the physical one, which differs from the repository's (separate finding).

## 4. Proposed dependency and implementation sequence (research advice; the ledger orders the work)

The mathematics of the packet is kept in full; only the order and the prerequisites change. Each step needs its own
owner authorisation and goes through the repository's gates: statement, freeze, blind review, route, proof, replay and
post-proof review.

0. **USER-SIM** (ledger row; awaiting the owner).
   - It is one closed HOP-E instance for the requested model. Its prerequisites all exist.
   - Its radius is HOP-E's L1 radius.
   - If tighter endpoints are wanted, RES-M is already proved and could give the radius of a second clause. That needs
     moment norms `‖H^j δ‖`, exact integers for rational hopping. It is a design choice for the statement, not new
     mathematics.
1. **RES-M radius in the development evaluators.** An engineering proposal, with no kind and no verdict: compute RES-M's
   radius beside the L1 radius, in Python and Rust independently, with the packet's adaptive portfolio as a research
   comparator only. Prerequisites: RES-M (proved) and RES-E (done). This is the smallest step that turns the packet's
   "direct balanced moments" into something the repository can use.
2. **GOAL-PCW.** Prerequisites: the owner's choice of PCW's first statements (ledger PCW), and RES-G v3 compiled,
   registered and frozen (ledger RES-G). No reserved RESG-v3 run before its registration. The packet's piecewise
   dual-weighted identity enters as a statement only in the repository's convention.
3. **GOAL-Q** (quadratic observable), after GOAL-PCW: the identity is convention-free, and the energy changes sign.
4. **RED-GRAM** (reduced-space defect Gram). Prerequisite: RES-E (done). It needs a new statement, the lift residual
   identity.
5. **SPEC-INERTIA** maps onto ledger row SPEC (prerequisite CHEB, proved). The H2 fixture is source-bound, not
   held-out.
6. **ROB-SENS/INV** maps onto ledger rows ROBUST (prerequisite PROP-U, proved) and SWEEP (prerequisite RES-G). The
   parameter direction is negated with the generator.
7. **TENSOR-LIFT and OPEN-BLOCH.** No ledger row and no repository prerequisite. They stay research-only until the
   owner gives them a row.

The packet's benchmark hypothesis (a checker cheaper than an independent recomputation) is untested. No measured
performance claim follows from anything in this intake.
