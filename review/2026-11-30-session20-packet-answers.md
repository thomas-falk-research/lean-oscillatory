<!--
SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>

SPDX-License-Identifier: CC-BY-4.0
-->

# The session-20 research-to-adoption packet of 2026-11-30: intake, re-run, and what follows (session 20)

Written by the lead, in the lead's words (lessons 46). This record exists before any statement of this session is
frozen, as rule 2 of `docs/lessons.md` requires: it says what the packet contained, what was run or compiled, when,
and how the session's work relates to it. Session numbering: the repository's previous session log is session 18
(`docs/progress/2026-11-29-session18-log.md`). An external session-19 packet was prepared after it and superseded by
this one before any repository intake (the packet keeps it byte for byte); no repository session 19 exists. This
session takes the number 20, as the owner's directive does.

## 1. Provenance

- Delivered by the owner into the session on 2026-11-30 (upload directory time 00:19Z): an archive
  `oscint-frontier-session20-2026-11-30.zip` of 1 432 877 bytes and a companion checksum file, with a directive to
  implement it as an engineering and formalization campaign under every repository rule.
- SHA-256 of the archive: `84f50f8161db92ed5770b5e906768eccf0dd3f9da7fd7afde48ec852a9df90db`, equal to the companion
  file's digest. Extracted into the session scratch directory, outside the repository. The internal manifest
  `SHA256SUMS` lists 143 files; all 143 verify. Integrity only: it says nothing about authorship or truth.
- Nested originals, by digest: the session-19 packet `7661fce5151fc3f1ca507ffc716305041c6e9186c4e5ab47e7bf9b42944a5fff`
  and the session-18 revised packet `fa70ab104f57dbb3700bd0f839854cda2b8a761436b4f1b51b9cd47eddc34d48`, both equal to
  their companion digests and to the values the packet states; the second is the archive whose intake is
  `review/2026-11-29-session18-packet-answers.md`.
- The packet says it was written against merged `main` at `ffb623e648a4a4d6a12ac457e450bbebee1686ff` (the merge of pull
  request 28). The remote state read at intake (git fetch, 2026-11-30T00:20Z) has `main` and the working branch
  `claude/nice-johnson-1vq2nh` both at that commit, clean, so there was nothing to reconcile. The clone was shallow;
  it was unshallowed (572 commits) before any stamp or evidence check (rule 7). Latest release: v0.7.0.
- CI on `ffb623e` at intake (read between 2026-11-30T00:24Z and 00:26Z, bracketed by the timestamps of the adjacent
  commands): `ci` run 46324398833 in progress (`quick` and `tools`
  completed with success, `consumer` still running its downstream checker); `verify` run 46324398823 in progress. Not
  a success yet; re-read before any claim that rests on it.
- It contains no Lean proof text. It contains: a master prompt, an authoritative schedule `IMPLEMENTATION.md`, a
  baseline record, proposed owner decisions, an adversarial register (S20-01 to S20-28), a claims register, a source
  ledger, eleven work packages (acceptance provenance, adoption, SPLX, OPT, SPLIT, RESIDUAL, CHEB, CONE,
  QUOTIENT/REGION, PROFILES, PROFILE2) and six carried forward (ASSURANCE, D4, HOP2, LOWER, NONLINEAR-ENDPOINT,
  PDE2), a proposed acceptance contract 0.3 with an expected-status table, a documentation overlay with a generator,
  Python prototypes (exact rational and Gaussian-rational oracles, an SPL extremum certificate and two verifiers,
  symbolic jet checks) and their receipts.

## 2. What was run, and the results

Every script was read as text before it ran; each ran from a separate scratch copy of the packet, outside the
repository, with Python 3.13.18 (`-B`), a scratch virtual environment holding SymPy 1.13.3 and mpmath 1.3.0, a
4 GB address-space limit and a 900 s timeout per command, 2026-11-30T00:23Z to 00:24Z.

- The twelve suites of the packet's reproduction list, normal and `-O` (24 runs): all exit 0. Counts printed, per
  mode: CHEB 1270 exact checks; QUOTIENT/REGION 1050; A5/D4 velocity and scaling 27 symbolic and rational; RESIDUAL
  2131 (seed 19028); SPLIT 920 (seed 19030); CONE 804 (seed 19029); PROFILES 13 symbolic plus 10 reduced-phase
  diagnostics; synthetic acceptance join 23; SPL certificate 17 exclusion cells, 1 curvature cell, 6 fault controls;
  the independent SPL verifier 17 cells and 2 curvature subcells; the SPL target-policy check with its 3 negative
  controls; the overlay's 5 synthetic assembly checks. Finite exact computations and identities of a prototype; they
  prove no analytic premise.
- The regenerated SPL certificate is byte-identical in both modes and to the packet's two copies (SHA-256
  `d75a1008723e051bd85c2aff9f313617cbbea339d0d31bd650930214e13a95ff`).
- Not re-run: the packet's 500-digit Chebyshev diagnostic and the replay of its session-19 receipts; the packet's own
  receipts stand for them, as its evidence and not as ours.
- Toolchain for this session: the elan installer fetched from the elan master branch has the SHA-256 that
  `toolchain.sha256` pins for the v4.2.4 script (`a620ff16…bf53`), and the Lean 4.35.0 archive downloaded separately
  has the pinned `7289597a…f268f6d`. Mathlib cache: 9031 files.

## 3. Evidence checks the packet listed as owed

- **Raw log digest of the PRP replay record (S20-04).** From the Git blob `8a0b2438364c1c7a9e34136603b56733119a6b9e`
  of `docs/replay/2026-11-29-session18-PRP-verify-all.txt` at `ffb623e` (206 243 bytes, SHA-256
  `b9b7b8becc0740c78639a128f975ff1543335de0f9f5f0f6cab6a5be3f10a290`), the bytes strictly between the line
  `# ---- log of the run ----` and the line `# ---- watcher log ----` (offsets 5093 to 187 250, 182 157 bytes, ending
  in a newline, no normalisation) have SHA-256 `5100d2ba1ffa9ae30053b8744b43bdaf627782f47656d832ef41a2df1e348db5`,
  the digest the record's header states. Each marker occurs exactly once. This shows that the log is the one the
  header describes; it is integrity of a committed file, not authenticity of the run.
- **Registry raw digest.** `stamps/statements.json` at `ffb623e` is the blob `cac5199871874245d30dd0ad0d07eb377b892e31`
  with SHA-256 `259b0a2506be6fababfe356f3912cd00372a919e4d0fc54c0799bbff6cc6d6bc`. This is a self-computed local value,
  not an independently trusted pin.

## 4. How the work relates to the packet

The schedule followed is the packet's `IMPLEMENTATION.md`, with the repository's rules taking precedence where they
differ. In the order of that schedule:

- **Hygiene (step 1).** The overlay's landing section is adopted in structure, not byte for byte: its opening drops
  two trust disclosures of the current README (statements are frozen and reviewed blind before any proof; six kernels
  replay every proof), which are kept. The body from `## What is proved` onward is preserved. The consumer page is
  added under `docs/consumer/` with the repository's standard header; its commands are run before it is committed.
- **Hardening (step 2), acceptance evidence (step 3).** Engineering lanes under the packet's WP-OPT, WP-ADOPTION and
  WP-ACCEPTANCE; no certificate kind is activated, no trust semantics change, and the acceptance manifest the packet
  proposes is not committed as an accepted record without the owner's decision on the design
  (`docs/design/2026-11-29-acceptance-provenance.md`). Contract 0.3 (step 4) needs that decision first.
- **SPLX (step 6).** The packet's statements SPLX-M and SPLX-V (the unique positive maximiser of `|κ|` on a bracket of
  width below 10⁻¹², and the best constant to within 10⁻¹⁴) are the next proof batch. The statements are written by
  the lead from the packet's prose; the packet has no Lean text. Two deviations from the packet's proof chain are
  decided here, before any freeze, and do not change the packet's constants:
  1. The packet proves strict concavity of `G = |κ₊|²` on `[8/5, 33/20]` by a polynomial interval bound of `G″`
     (series degree 97). The route here uses point enclosures of `κ₊`, `κ₊′` and `κ₊″` at `13/8` and the Lipschitz
     constants that the proved SPL-N facts already give (`|κ₊″| ≤ 2/x`, `|κ₊‴| = |e^{ix²/2}| = 1`); the lead's
     50-digit diagnostic (exploratory, not a registered test) puts `G″` between −0.612 and −0.585 on the cell, against
     a Lipschitz variation below 0.1 over the half-width 1/40. No interval arithmetic over polynomials is needed in
     Lean.
  2. The packet's enclosures use 48 series terms; the SPL-N infrastructure proves 32 (`SplnTaylorFacts`, valid on
     `[0, 4]`). The lead checked in exact rational arithmetic, mirroring the SPL-N checker term for term
     (`numerics/review/splx_exact_checks.py`, output `numerics/results-splx-exact-checks-2026-11-30.txt`, run before
     any registration and so not a pre-registered test), that 32 terms suffice for every inequality of the route:
     the packet's 17 exclusion cells at `72197399/10⁸`, the cell `[a, b]` at `U`, a strict lower bound at the
     packet's sample point at `L`, the signs `G′(a) > 0` (enclosure `[4.07, 4.11]·10⁻¹³`) and `G′(b) < 0`
     (`[−2.98, −2.55]·10⁻¹⁴`), and `G″ ≤ −0.348` on the whole curvature cell by the Lipschitz route; eight negative
     controls are each detected.
  3. The packet allows `L ≤ |κ(x*)|`; the exact check shows a strict margin (`|κ(c)| − L` above `7·10⁻¹⁵` against an
     enclosure error below `10⁻¹⁵`), so SPLX-V states `L < |κ(x*)|`.
  The drafts state four propositions: SPLX-M and SPLX-V as in the packet, SPLX-K (SPL-K with the constant `U`) and
  SPLX-B (the best constant as an `IsLeast`, the packet's optional statement). The packet's separate sharpness form
  "no `c < L`" is not stated: it follows from SPLX-B and SPLX-V.
- **Later steps** (SPLIT, RESIDUAL, CHEB, CONE, QUOTIENT/REGION, LOC-S, TRANS, A5L, PROFILE2, D4, PDE): their proof
  routes are paper candidates of the packet; none is frozen in this session unless this record is amended before the
  freeze. The stronger PROFILE2 rates stay proof candidates; the weaker routes of WP-PROFILES remain the fallback.
- **Not taken up:** the arithmetic/RH work package (deferred by the owner) and Report D (absent).

## 5. Disposition of the packet's own claims at intake

| Packet claim | At intake |
|---|---|
| Archive and nested originals intact | VALIDATED (section 1) |
| Prototype suites pass, SPL certificate reproducible | VALIDATED by re-run (section 2), as finite computations only |
| PRP record's log digest equals its header | VALIDATED (section 3) |
| 115 statements machine-checked as stated on merged main | unchanged project record; not re-replayed here; the post-merge CI was still running at intake |
| SPLX, CHEB, QUOTIENT/REGION, PROFILE2, RESIDUAL, CONE mathematics | proof candidates; no formal claim |
| Acceptance 0.3 policy and manifest | proposals awaiting the owner's decision |

## 6. Amendment of 2026-11-30, after the owner's decisions (appended; sections 1–5 unchanged)

Appended by the lead after the owner's second directive of 2026-11-30
(`docs/decisions/2026-11-30-session20-owner-decisions.md`), before any statement of the batches named here is
written or frozen. Section 4 said that the later steps would not be frozen in this session "unless this record is
amended before the freeze"; this is that amendment.

- **Continuation.** The session continues on the same branch through the packet's dependency graph. The next
  statement batches are CHEB-P/R (packet step 8, WP-CHEB) and SPLIT/MOM/RES (step 7, WP-SPLIT and WP-RESIDUAL). Each
  follows the full order of rule 2 and the rules in force: prose and draft Lean statements, a sanity layer with
  planted controls, a challenge and comparator, a registered numeric test where one applies, the freeze stamp, blind
  pre-proof reviews with stamped answers, a route with its referee, proofs, post-proof reviews, a stamp, a full
  isolated replay and the Bitcoin anchors. The packet's proof routes and prototypes are candidates and independent
  reference material, not trust roots. The machine-checked FRG and PRP theorems may be used as Lean premises (owner
  decision 6).
- **Engineering lanes** now authorised: acceptance producer hardening and a scoped partial manifest (option B);
  strict contract 0.3 with independent Python and Rust checkers 0.5.0 (development only); the half-depth recurrence
  as an identical-result optimisation, kept apart from new bounds and new certificate semantics; adoption (ADOPT-M0/M1,
  the contract's transport wording, external worker limits, the 22 inputs of 0.4.1); the REP-B memory qualification.
  HOP-E activation is conditional on every condition of owner decision 5.
- **Unchanged:** no merge, release, tag or publication; the arithmetic/RH package stays deferred; Report D is absent
  and nothing rests on it; no novelty or priority claim.
- The packet's claims stay as dispositioned in section 5. The decision on the acceptance policy (the last row) is now
  taken: option B with a scoped partial manifest, and contract 0.3 as an opt-in strict format.

## 7. Amendment of 2026-11-30, batch CONE (appended; sections 1–6 unchanged)

Appended by the lead before any statement of batch CONE is committed or frozen. The statements were drafted in the
session scratch directory from 22:02Z, after the CHEB and SPLIT proofs, while the full replay of f3a2d6d ran (no Lean
ran for them until it ended). Section 6 named CHEB-P/R and SPLIT/MOM/RES as the next batches; owner decision 9
continues the programme through the packet's dependency graph, whose next Lean step is CONE-W/E (packet step 10,
work package WP-CONE).

- **Batch CONE.** The packet's CONE-W (weighted `ℓ²` envelope, tail and amplitude bounds for unit data on the infinite
  lattice, with the rate `B_q` read off the stencil) and the composite of a proposed kind `hop-tail` with the rational
  rate `B′_q` and the exact exponential majorant of WP-CONE C3. The lead's drafts state five propositions: CONE-W, CONE-T
  and CONE-A (the packet's three inequalities, as separate statements), CONE-X (the majorant, under `x/2^j < n + 2`,
  which is what its geometric tail needs, instead of the packet's reduction to `x/2^j ≤ 1`) and CONE-E (the composite,
  with real `t`, `q`, `Q`). Not stated: the packet's open compression `P H P` and general initial data (it says
  "separately freeze"), the Fourier-multiplier rate, and anything about a checker, contract or budget.
- **Order** as in section 6: sanity layer with planted controls, challenge and comparator, a registered numeric test,
  the freeze stamp, blind pre-proof reviews with stamped answers, a route with its referee, proofs, post-proof reviews,
  a stamp, a full isolated replay, the Bitcoin anchors. The packet's route (C2) and prototype `cone.py` are reference
  material, not trust roots; the machine-checked FRG and PRP theorems may be used as Lean premises.
- **Unchanged:** freezing CONE-E activates nothing; no checker implements `hop-tail`; no novelty or priority claim.
