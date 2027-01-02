<!--
SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>

SPDX-License-Identifier: CC-BY-4.0
-->

# Changelog

Versions follow semantic versioning from v0.3.0 (`docs/policy.md`): before 1.0.0, a minor version (0.y.0) may change
statements and says so under "Statement changes"; a patch (0.y.Z) changes no statement, commitment, statement file
or `proved_by` name. Every release lists its statement changes, even when there are none.

## Unreleased (development branch)

### Statement changes

Batch ORD freezes four specifications for order enumeration, truncation over tuples,
signed coefficient recurrence and periodic images (`stamps/20270101T030558Z-fea92d219d9c`).
All four results are machine-checked as stated. The [accepted replay](docs/replay/2027-01-01-session25-ORD-verify-all.txt)
of `7de80f9` follows a rejected first attempt with a stale count in a supplementary check.
See the [review answers](review/2027-01-01-ORD-post-proof-answers.md) and the
[detector examples](experiments/ring-lab/README.md#check-the-sparse-series-itself).
The general identification of the order series with the evolution remains
[informal](docs/ORD-factorization.md). The release and certificate formats are unchanged.

Batch SPARSE adds three frozen specifications for signed sparse sums, rounded intervals and a
detector check independent of the sparse algorithm (`stamps/20261231T064217Z-3cc34d185806`). The proofs and review sequence are described in `docs/STATUS.md`.
The sparse experiment retains its existing trust level.

SPARSE-READ (`stamps/20261231T082605Z-b743353cd9e2`) supersedes SPARSE-BOX after a major finding in the
sanity layer. The new statement adds exact midpoint error bars. The previous statement remains pinned.
The four Lean proofs cover series truncation under explicit assumptions and independent
Taylor verification of individual detector readings. The optional
`experiments/ring-lab/lean_witness.py` emits reviewable Lean inputs for small cases.
The sparse producer and the generator both remain untrusted.
The [full replay](docs/replay/2026-12-31-session24-SPARSE-verify-all.txt) of
`64cccb7` passed for all 141 statements. SPARSE-TAIL, SPARSE-BOX, SPARSE-ENTRY
and SPARSE-READ are machine-checked as stated. The
[post-proof reviews](review/2026-12-31-SPARSE-post-proof-answers.md) prompted a
compatibility clarification and stronger generator tests. The sideband study
reproduces its archived results with both the original and expanded registry pins.

Batch CONE (`OscInt/Statements/FiniteRangeCone.lean`, stamp `stamps/20261202T165633Z-21affbe4ee5e`): five new entries, CONE-W, CONE-T, CONE-A,
CONE-X and CONE-E, stated and frozen on 2026-12-02; pre-proof answers stamped
`stamps/20261202T180034Z-4ba28023dd56`; proved in Lean on 2026-12-02 (route `docs/proof-CONE.md`); post-proof reviews
answered (`review/2026-12-02-CONE-post-proof-answers.md`); replayed on 2026-12-03
(`docs/replay/2026-12-03-session21-CONE-verify-all.txt`: RESULT PASS, six kernels, 134 of 134 statements, 35 of 35
comparator configurations), so the five entries are machine-checked as stated. No existing entry changes.

Batch SIM (`OscInt/Statements/SimEntry.lean`, stamp `stamps/20261204T143951Z-b0ce22d0ae83`): two new entries, SIM-ENTRY-2
and SIM-ENTRY-8, concrete instances of HOP-E on the chain, stated and frozen on 2026-12-04; pre-proof answers stamped
`stamps/20261204T152441Z-2510460a7767`; proved in Lean on 2026-12-04 (route `docs/proof-SIM.md`; final theorems
`OscInt.API.simEntryTwo`, `OscInt.API.simEntryEight`); post-proof reviews answered
(`review/2026-12-04-SIM-post-proof-answers.md`); comparator accepted by six kernels; replayed on 2026-12-04
(`docs/replay/2026-12-04-session22-SIM-verify-all.txt`: RESULT PASS, six kernels, 136 of 136 statements, 36 of 36
comparator configurations, every pre-registered obligation and a supplementary check passed; addendum
`docs/replay/2026-12-04-session22-SIM-verify-all-addendum.txt`), so the two entries are
machine-checked as stated. No existing entry changes. A second addendum
(`docs/replay/2026-12-04-session22-SIM-verify-all-addendum-2.txt`, after the session-wide closeout audit) records that
both obligation checks missed altered logs whose blocks were not bound to their configurations or manifests, and a
third check of those bindings, written after the run, which passes on the real log (6 of 6).

Batch USIM (`OscInt/Statements/UserSim.lean`, stamp `stamps/20261205T170834Z-299b747f7623`): one new entry, USER-SIM-1, an instance of
HOP-E for a model the owner specified (complex hopping, an on-site term, source −2, detector −1, time 1/5), stated and
frozen on 2026-12-05; pre-proof answers stamped
`stamps/20261205T175339Z-195a9dc214b1`; proved in Lean on 2026-12-05 (route `docs/proof-USIM.md`; final theorem
`OscInt.API.userSimOne`); comparator accepted by six kernels
(`docs/replay/2026-12-05-session23-USIM-integration-checks.txt`); post-proof reviews answered
(`review/2026-12-05-USIM-post-proof-answers.md`); replayed on 2026-12-05/06
(`docs/replay/2026-12-05-session23-USIM-verify-all.txt`: RESULT PASS, six kernels, 137 of 137 statements, 37 of 37
comparator configurations; the three registered checks pass and catch each of 51 planted faults). A fresh-context
audit then built 16 altered logs that the three registered checks also pass; a strict structural check written after
the run (`docs/replay/prereg/2026-12-05-session23-USIM-posthoc/`, not pre-registered) catches all 16 and passes the real
run (addendum `docs/replay/2026-12-05-session23-USIM-verify-all-addendum.txt`). The entry is machine-checked as
stated on that evidence together: the registered checks, the post-hoc strict check, the reading of the log and the
audit. No existing entry changes.

### Other changes (session 23)

- Replay checking method version 2 (`docs/replay/method/2026-12-06-replay-checks-v2/`), for the next acceptance
  replay to register; owner decision `docs/decisions/2026-12-06-session23-owner-approval-and-closeout.md`.
  - The changes:
    - a registration verifier, run before anything else;
    - the strict structural check registered with the three existing checks, as 37 named conditions;
    - the tree after the run and the working-tree content on disk recorded and verified;
    - the 67 controls kept, and 91 planted controls in all, each with its intended reason;
    - every condition killed by mutation.
  - Two fresh-context reviews were answered (`REVIEWS.md`).
  - 22 alterations known to pass all four checks are recorded one by one (`KNOWN-UNDETECTED.md`, ledger row
    EVID-BIND).
  - Qualified at L1 on one base. Not yet used on a replay, and not exhaustive protection against manipulated
    evidence.
  - The session-23 registration, its results and its post-hoc check are unchanged.

### Other changes (session 22)

- `tools/release_pins.py`: a git child's whole input is written before its output is awaited, so the release-pin tests
  no longer time out under Python 3.12 (the cause of the failed post-merge CI of `main` 406e3fa; ledger row
  G0-CI-22, closed on 2026-12-05 on green post-merge `ci` and `verify` of `main` f8fe070). Regression tests in
  `tools/test_release_pins.py`.
- `python/oscint_cert/trajectory.py` (new, EXPERIMENTAL, not exported from `oscint_cert`): a typed front end over the
  development residual evaluator. It issues no verdict and no certificate, and nothing it reports is proved or
  machine-checked. Tests `python/tests/test_trajectory.py`; examples `examples/python/trajectory_seed.py` and
  `examples/python/sim_entry_journey.py` (one model at three levels of assurance), whose regression test
  `python/tests/test_sim_journey.py` runs in CI. The package version stays 0.5.0.
- `experiments/pcw/`: paper-level drafts of positive-comparison witnesses with an exact checker and tests; nothing
  frozen or proved in Lean.
- `docs/design/2026-12-04-repc-replay-measurements.md`: where the replay's time goes, with options for the owner; no
  tool, target or obligation changed.
- Records of the session-22 close: the post-merge evidence of `main` f8fe070 and the closure of G0-CI-22 (session log
  and ledger), the owner decision `docs/decisions/2026-12-05-session22-postmerge-followup-authorisation.md` and the
  final hand-over block of `docs/HANDOFF.md`. Records only.

### Other changes (session 21)

- `tools/release_pins.py`: `record-release` and `rewrite` are one journaled transaction over the managed pin lines, the
  release's commit record and the git index, with a `recover` subcommand; refusals, the record rule and the scope guard
  are unchanged. Known limits are in the tool's documentation ("Not guaranteed").
- `python/oscint_cert/rational.py`: an import-time fix for Python 3.11 (integer representation limits read as
  attributes). No certificate, contract or verdict changes; the package version stays 0.5.0.
- A residual evaluator, for development only, in both checker packages (`python/oscint_cert/residual.py`,
  `rust/oscint-cert/src/residual.rs`; specification `docs/dev/residual-evaluator-spec.md`, version 0, with fixtures). It
  issues no verdict and no certificate, defines no certificate kind, and nothing is machine-checked by it.
- `make inventory` and a preflight in `verify_all`: a read-only inventory of build products whose source is gone.
- The Lean setup action installs its apt packages through a bounded retry script that fails closed.
- `tools/check_docs.py` looks for cited paths in the history of HEAD, not of every local branch.
- `tools/check_comparator_jobs.py`: a read-only auditor of the comparator jobs of a `verify` run.

## v0.8.0 — 2026-12-02

A minor release (prepared; the owner publishes). Before 1.0.0 a minor release may change statements; this one changes no
existing statement's text, commitment or stamp. It adds 43 statements (batches SPL, TRI, K2, SPL-N, A5U, LOC2, FRG, PRP,
SPLX, CHEB and SPLIT), all proved and machine-checked as stated, so all 129 statements are. It also carries the
experimental certificate checkers 0.5.0 (unpublished; `hop-entry` gated), an experimental workflow facade for the Python
checker, audited citation metadata, and the documentation of batch CONE (its draft Lean files are in the history at
01d8042, not in this release's tree; no claim). Statement fidelity has been reviewed by AI referees, not yet by a human
expert. Release notes: `docs/release-notes/v0.8.0.md`.

### Statement changes

Batch SPL (`OscInt/Statements/StationaryLeading.lean`, stamp `stamps/20261120T002727Z-5491b10bc8ae`): four new entries,
proved in Lean on 2026-11-20, post-proof reviews answered, replayed (`docs/replay/2026-11-20-SPL-verify-all.txt`): machine-checked as stated,
- SPL-I `StationaryLeadingIdentityStatement` (`proved_by` `OscInt.API.stationaryLeadingIdentity`);
- SPL-S `StationaryLeadingStatement` (`proved_by` `OscInt.API.stationaryLeading`);
- SPL-K `StationaryLeadingSevenEighthsStatement` (`proved_by` `OscInt.API.stationaryLeadingSevenEighths`);
- SPL-A `StationaryLeadingAttainedStatement` (`proved_by` `OscInt.API.stationaryLeadingAttained`).

No existing statement's text, commitment or stamp changes. The identity SPL-I is classical in substance (the
two-sided case of Erdélyi's remainder representation, with one term folded into the kernel); the bounds with this
kernel (SPL-S, SPL-K) and their sharpness (SPL-A: the supremum of the kernel is the best constant; 7/8 is not sharp)
were not found in the literature searched (`docs/prior_art.md`); nothing is claimed as new.

Batch TRI (`OscInt/Statements/TriangularAniso.lean`, stamp `stamps/20261127T060115Z-bb3a05c4b143`): four new entries,
proved in Lean on 2026-11-27, post-proof reviews answered, replayed (`docs/replay/2026-11-27-TRI-verify-all.txt`, with
its erratum): machine-checked as stated, for the phase `cos k₁ + cos k₂ + α cos(k₁ + k₂)`,
- TRI-K `TriClassificationStatement` (`proved_by` `OscInt.API.triClassification`): for `α ≠ 0` every point is A1/A2,
  A3 or A5;
- TRI-X `TriA5LocusStatement` (`proved_by` `OscInt.API.triA5Locus`): A5 points occur only for `|α| = 1/(2√2)`, only
  at `(θ, −θ)`, `(−θ, θ)` mod 2π, `θ = arccos(−2α)`;
- TRI-W `TriA5WitnessStatement` (`proved_by` `OscInt.API.triA5Witness`): both points are A5, and every reduced curve
  gives sixth derivative `−60√2 · sign α`;
- TRI-Q `TriQuarticStatement` (`proved_by` `OscInt.API.triQuartic`): the jet invariant
  `D²[w,w]D⁴[v⁴] − 3(D³[v,v,w])²` is `−12` at `(π/2, π/2)` for `α ≠ 0` and `12(8α² − 1)` at `(θ, −θ)` for
  `0 < |α| ≤ 1/2`.

Batch K2 (`OscInt/Statements/TriangularDecay.lean`, stamp `stamps/20261128T013824Z-c5c04f495284`): six new entries,
proved in Lean on 2026-11-28, post-proof reviews answered, replayed (`docs/replay/2026-11-28-K2-verify-all.txt`, with
its erratum): machine-checked as stated,
- K2-L `ReducedOrderBoundStatement` (`proved_by` `OscInt.API.reducedOrderBound`): a nonzero m-th reduced derivative
  gives `t^{−(1/2 + 1/m)}` near `k₀`, uniformly over every linear term;
- K2-MA `MonomialAsymptoticStatement` (`proved_by` `OscInt.API.monomialAsymptotic`): `Re C ≥ 1/(12m)` for
  `C = ∫ e^{iσx^m} dx`, with an explicit remainder for plateau cutoffs;
- K2-ML `MonomialLowerStatement` (`proved_by` `OscInt.API.monomialLower`): `|∫ b e^{itσx^m}| ≥ t^{−1/m}/(24m)` beyond
  `t^{1−1/m} ≥ 96 r^{1−m}`;
- K2-F `TorusLocalizationStatement` (`proved_by` `OscInt.API.torusLocalization`): a bound on every lattice coefficient
  bounds a χ-localised integral at every real velocity;
- K2-U `TriDecayUpperStatement` (`proved_by` `OscInt.API.triDecayUpper`): `|triKernel α t n| ≤ C_α t^{−triRate α}`
  (2/3 at `α ∈ {0, ±1/(2√2)}`, else 3/4), all real `t ≥ 1`, all sites;
- K2-D `TriDecayLowerStatement` (`proved_by` `OscInt.API.triDecayLower`): for real `t ≥ T_α` some site has
  `|triKernel α t n| ≥ c_α t^{−triRate α}`.

The TRI and K2 entries were added in session 17; they had been omitted from this section (`docs/STATUS.md` had
them throughout). No existing statement's text, commitment or stamp changes.

Batches SPL-N, A5U and LOC2 (stamp `stamps/20261128T135153Z-9d2a650ee1ec`; review answers stamped
`stamps/20261128T154444Z-e9c0ea9fb732`): six new entries, proved in Lean on 2026-11-28, post-proof reviews answered
(stamped `stamps/20261128T174120Z-0300fe13b7d5`), replayed (`docs/replay/2026-11-28-session17-verify-all.txt`, commit
f5d53bd): machine-checked as stated,
- SPL-NU `SplKernelCapStatement` (`proved_by` `OscInt.API.splKernelCap`): `|κ(τ)| ≤ 360987/500000` for every real τ;
- SPL-NL `SplKernelLowerStatement` (`proved_by` `OscInt.API.splKernelLower`): `|κ(8123/5000)| > 72197399/10⁸`, a
  point value, not the location of the maximum;
- SPL-NK `StationaryLeadingSharpStatement` (`proved_by` `OscInt.API.stationaryLeadingSharp`): SPL-K with the
  constant 360987/500000;
- SPL-NC `StationaryLeadingSharpnessStatement` (`proved_by` `OscInt.API.stationaryLeadingSharpness`): no constant
  `c ≤ 72197399/10⁸` bounds the remainder;
- A5U `TriCrossoverUpperStatement` (`proved_by` `OscInt.API.triCrossoverUpper`,
  `OscInt/Statements/TriangularCrossover.lean`): `|triKernel α t n| ≤ C t^{−2/3} E(|α − a₀| t^{1/3})`, with `E(s) = 1`
  for `s ≤ 1` and `s^{−1/4}` otherwise, uniformly for `|α − a₀| ≤ r` near each `a₀ = ±1/(2√2)`; an upper bound only,
  no uniform lower bound is stated;
- K2-FQ `TorusLocalizationC2Statement` (`proved_by` `OscInt.API.torusLocalizationC2`,
  `OscInt/Statements/TorusLocalizationC2.lean`): K2-F for `C²` cutoffs with the explicit constant
  `4((3/2)‖χ‖ + ‖∂₁χ‖ + ‖∂₂χ‖ + ‖Δχ‖)`.

No existing statement's text, commitment or stamp changes. The constants and routes come from an external research
packet (`review/2026-11-28-postK2-packet-answers.md`); nothing is claimed as new. Report D (the constant 38/5) was not
opened: its report is not available to the repository.

Batch FRG (`OscInt/Statements/FiniteRange.lean`, stamp `stamps/20261129T022051Z-ef8ba3f62348`; pre-proof answers
stamped `stamps/20261129T031608Z-b821660f557a`): four new entries, proved in Lean on 2026-11-29, post-proof and claims
reviews answered (stamped `stamps/20261129T042557Z-d634a122eb9e`), replayed
(`docs/replay/2026-11-29-session18-verify-all.txt`, commit 8240068): machine-checked as stated, for
`u′ = iHu`, `(Hg)(x) = Σ_{z∈S} h(z) g(x − z)` on `ℓ²(ℤ^d)` with a finite set `S` and any `h`,
- FRG-E `FiniteRangeExistsUniqueStatement` (`proved_by` `OscInt.API.finiteRangeExistsUnique`): every datum has exactly
  one solution;
- FRG-N `FiniteRangeNormStatement` (`proved_by` `OscInt.API.finiteRangeNorm`): for Hermitian `h` every solution keeps
  its norm;
- FRG-T `FiniteRangeTaylorStatement` (`proved_by` `OscInt.API.finiteRangeTaylor`): for Hermitian `h`,
  `|u(t, x) − Σ_{k≤N} (it)^k/k! (H^k f)(x)| ≤ (|t|M)^{N+1}/(N+1)! ‖f‖` with `M = Σ_S |h|`;
- FRG-K `FiniteRangeKernelStatement` (`proved_by` `OscInt.API.finiteRangeKernel`): `u(t, x) = Σ_y G(t, x − y) f(y)`,
  absolutely convergent, `G(t, n) = (2π)^{−d} ∫_{[−π,π]^d} e^{i(tP(k) + n·k)} dk`; its Hermitian hypothesis is not
  used (`docs/statements.md`, clarification FRG-b).

No existing statement's text, commitment or stamp changes. The mathematics is classical (bounded generators, Taylor
remainders, Fourier series on the torus); nothing is claimed as new. These are scalar results: no matrix phase
classification and no finite-device scattering claim follows from them.

Batch PRP (`OscInt/Statements/FiniteRangePropagation.lean`, stamp `stamps/20261129T112906Z-0ccafd7f37d8`; pre-proof
answers stamped `stamps/20261129T131153Z-865ea680ab04`): five new entries, proved in Lean on 2026-11-29, post-proof
and claims reviews answered (`review/2026-11-29-PRP-post-proof-answers.md`), machine-checked as stated by the
replay of c9a7bda (`docs/replay/2026-11-29-session18-PRP-verify-all.txt`), on the frozen definitions of batch FRG:
- PROP-P `FiniteRangeEnclosureStatement` (`proved_by` `OscInt.API.finiteRangeEnclosure`): for Hermitian h, the real
  part, imaginary part, modulus and squared modulus of `u(t, x)` lie within the Taylor radius of FRG-T of those of
  the Taylor polynomial (with the cap ‖f‖);
- PROP-S `FiniteRangeSupportStatement` (`proved_by` `OscInt.API.finiteRangeSupportBound`): the Taylor polynomial of
  `δ_y` vanishes outside the reachable set, and a bound m on it there gives `|u(t, x)| ≤ min(1, m + r_N)` at every
  site;
- PROP-U `FiniteRangePerturbationStatement` (`proved_by` `OscInt.API.finiteRangePerturbation`):
  `‖u(t) − v(s)‖ ≤ min(2, |t − s| M_h + |s| M_{h−g}, |t − s| M_g + |t| M_{h−g}) ‖f‖` for two Hermitian hoppings;
- PROP-R `FiniteRangeRecurrenceStatement` (`proved_by` `OscInt.API.finiteRangeRecurrence`): the exact
  Gaussian-integer recurrence `A_N/((bD)^N N!)` equals the Taylor polynomial of `δ_y` at `t = a/b`, `h = c/D`;
- HOP-E `HopEntryStatement` (`proved_by` `OscInt.API.hopEntry`): the single composite statement of the certificate
  kind `hop-entry` (unique solution from `δ_y`, the four enclosures with the recurrence's centre and the rational mass
  M').

No existing statement's text, commitment or stamp changes. Classical mathematics; nothing is claimed as new. Scalar
hopping on the infinite lattice only: no matrix-valued hopping, no finite device, no phase classification.

Batch SPLX (`OscInt/Statements/StationaryLeadingExtremum.lean`, stamp `stamps/20261130T015014Z-4e8624a6180c`;
pre-proof answers stamped `stamps/20261130T050335Z-c71b293f3409`): four new entries, proved in Lean on 2026-11-30;
post-proof reviews answered; machine-checked as stated by the full replay of 9668d7d
(`docs/replay/2026-11-30-session20-SPLX-verify-all.txt`):
- SPLX-M `SplKernelArgmaxStatement` (`proved_by` `OscInt.API.splKernelArgmax`): `|κ|` has exactly two maximisers
  `±x*` on the real line, with `x*` in an interval of width `1/(5·2³⁸) < 10⁻¹²`;
- SPLX-V `SplKernelMaxValueStatement` (`proved_by` `OscInt.API.splKernelMaxValue`): the maximum lies in
  `(72197399899801/10¹⁴, 36098699949901/(5·10¹³)]`, an interval of width `10⁻¹⁴`;
- SPLX-K `StationaryLeadingTightStatement` (`proved_by` `OscInt.API.stationaryLeadingTight`): the remainder bound of
  SPL-K with the constant `36098699949901/(5·10¹³)`, an upper bound of the best constant, not the best constant (the
  non-pinned corollary `OscInt.SPLXAux.splx_kernel_le_U_sub` gives `|κ| ≤ U − 10⁻¹⁵`);
- SPLX-B `StationaryLeadingBestConstantStatement` (`proved_by` `OscInt.API.stationaryLeadingBestConstant`): the best
  constant of that bound is `|κ(x*)|` (`IsLeast`).

No existing statement's text, commitment or stamp changes. SPLX-K follows from SPLX-V with the proved SPL-S, and SPLX-B
from SPLX-M with the proved SPL-S, SPL-A and SPL-N part N10 (clarifications SPLX-a and SPLX-b; both implications
compiled); they are not independent evidence. Post-proof reviews answered (`review/2026-11-30-SPLX-post-proof-answers.md`:
FAITHFUL, SOUND, no failing regime found; findings against the records only). Planted controls composed with the proofs
(`docs/replay/2026-11-30-SPLX-plants-closed.txt`): 20 of the 30 refuted without a hypothesis, the other 10 true.
The route and its exact rational certificate come from the external research packet of 2026-11-30
(`review/2026-11-30-session20-packet-answers.md`). A targeted search found no source for this maximiser or this
constant (`docs/prior_art.md`); it is not exhaustive, and nothing is claimed as new.

Batches CHEB (`OscInt/Statements/ChebPropagation.lean`) and SPLIT (`OscInt/Statements/SplitTaylor.lean`), stamp
`stamps/20261130T140411Z-2ca5fddf5271`: ten new entries, stated, blind-reviewed (FAITHFUL ×10, TRUE ×10; answers
stamped `stamps/20261130T161335Z-485d68e7c3d1`), route-reviewed (all parts SOUND; the parts were drafted in scratch while the route referee ran and integrated after
its answers) and proved in Lean on 2026-11-30, post-proof reviews answered (FAITHFUL, SOUND, no failing regime;
answers stamped `stamps/20261130T191339Z-c55759b63726`), and machine-checked as stated by the full replay of f3a2d6d
(`docs/replay/2026-11-30-session20-CHEB-SPLIT-verify-all.txt`: RESULT PASS, six kernels, 129 of 129 statements; one
watcher sample of 245 saw stub scripts named `lake` from an agent's cargo test, not Lean, as the record says):
- CHEB-C `ChebCoeffStatement` (`proved_by` `OscInt.API.chebCoeffIdentity`): the truncated exponential series as a
  Chebyshev sum with coefficients `c_n(a, M)`;
- CHEB-P `ChebScalarStatement` (`OscInt.API.chebScalarBound`): the scalar radius `e_{N,M}(a)` on `[−1, 1]`;
- CHEB-N `ChebContractionStatement` (`OscInt.API.chebContraction`): `T_n(𝒮)` is a contraction of `ℓ²`;
- CHEB-E `ChebPropagationStatement` (`OscInt.API.chebPropagation`): Chebyshev propagation with radius
  `e_{N,M}(tR) ‖f‖`;
- CHEB-R `ChebHalfDepthStatement` (`OscInt.API.chebHalfDepth`): the half-depth identities at a site;
- CHEB-X `ChebRecurrenceStatement` (`OscInt.API.chebRecurrence`): the exact Gaussian-integer recurrence;
- CHEB-M `HopChebModulusStatement` (`OscInt.API.hopChebModulus`): the composite statement of the proposed kind
  `hop-cheb-modulus` (no checker implements it; it is not a certificate kind);
- SPLIT-T `SplitWalkStatement` (`OscInt.API.splitWalk`), SPLIT-G `SplitGaussWalkStatement`
  (`OscInt.API.splitGaussWalk`): the half-depth walk identities;
- RES-M `SplitMomentStatement` (`OscInt.API.splitMoment`): the moment radius.

No existing statement's text, commitment or stamp changes. Everything is classical; nothing is claimed as new
(`docs/prior_art.md`).

### Citation and archive metadata (2026-12-01)

- Metadata audit; no version, date, release or statement changes. Every DOI and arXiv identifier in `CITATION.cff`,
  `.zenodo.json`, `codemeta.json`, `docs/references.bib` and `docs/prior_art.md` was fetched again on 2026-12-01
  (Crossref, arXiv, doi.org) and compared field by field: all resolve and agree, except one record that has moved on
  (Akramov et al., Phys. Lett. A: now volume 601, issue date January 2027; corrected). `docs/references.bib` gains
  19 works that `docs/prior_art.md` cites and the file lacked (for batches SPL, SPLX, CHEB and SPLIT, and the 2011
  paper that "Ikromov–Müller" may mean), each checked the same way (two say NOT VERIFIED: Erdélyi's 1956 book and the
  external Lean file); `.zenodo.json` cites them (it lists classes A, B and D of that file, now said in its notes),
  and `CITATION.cff` and `codemeta.json` add Erdélyi's 1955 report, whose remainder representation SPL-I is a case
  of (they list class A and the Lean 4 and Mathlib papers; `codemeta.json` also gains the Mathlib pull request that
  `CITATION.cff` already cited). The
  abstract of `CITATION.cff` and the descriptions of `.zenodo.json` and `codemeta.json` are one text again (the
  abstract read "non- stationary"), and gain a paragraph on the 43 statements and the certificate checkers 0.5.0 of
  the development branch, to be folded into the first paragraph at the next release. Keywords: six terms and seven
  MSC2020 codes for that content, and the titles of the nine existing codes as msc2020.org gives them (35Q41 had lost
  "and Dirac equations"). The README's first screen, `llms.txt` and `docs/README.md` now name the audience, the
  strongest machine-checked results and all 43 unreleased statements (the README had the checkers at 0.4.1 and
  listed only SPLX as development-only; `llms.txt` stopped at batch LOC2; `docs/README.md` at batch HW), and the
  README gives the v0.7.0 version DOI and a BibTeX example for it.

### Process and tooling (session 20)

- The v0.7.0 version DOI `10.5281/zenodo.24396533` (read from the Zenodo API on 2026-11-30 at 23:57Z: version 0.7.0, published
  2026-11-20, concept DOI `10.5281/zenodo.24021328`) was never recorded; it is now in `CITATION.cff` and the README.
- `make lean-replay JOBS=N` (and `make verify-all JOBS=N`): only a `JOBS` given on the make command line sets the
  replay's worker count; a `JOBS` in the environment is ignored; the value reaches the replay as an exported variable,
  never as shell text (a quote in it no longer breaks the command), and `JOBS=` is passed empty, which the replay
  rejects (findings L3, N2 of `review/2026-11-29-hop-entry-repb-review-answers.md`). Controls: four new cases in
  `tools/test_makefile_failclosed.py`, each failing on the old Makefile.
- Certificate checkers 0.4.1 (Python and Rust; contract unchanged; `hop-entry` stays gated). The gate's reason now
  reads "hop-entry is gated (contract 0.2, section 8): the owner has not lifted the gate" in both checkers: the old
  text said HOP-E had not passed the acceptance protocol, which the project's records no longer support. Python only:
  the conformance envelope of section 8 item 4' is decided exactly, with `|R_N(y)| <= 2000` computed from the offsets
  (also those with coefficient 0) by a bounded frontier search before the recurrence, instead of from the live support
  during it; outside the envelope a site-work budget `|R_N(y)| * max(1, |S|) * max(1, N) <= 2*10^7` is checked
  before any dictionary is built, so every dictionary of the recurrence is bounded by `|R_N(y)|` in advance; powers
  of `ia` are formed incrementally. Every input in the envelope is decided as before; 22 inputs outside it that 0.4.0
  decided are now UNRESOLVED by the new budget (permitted by item 4'), none the other way. Differential: 1562
  certificates, 0 disagreements, 1055 expected statuses, 0 wrong (`python/tests/differential-2026-11-30-hop-entry.txt`).
- README landing section and the consumer guide `docs/consumer/README.md` (session-20 overlay, reconciled; the body
  of the README is unchanged but for one stale phrase). Both checker READMEs now say that the byte limits bound
  bytes, not time: a stalled pipe or a FIFO with no writer blocks either checker (reproduced; no behaviour change).
- Experimental examples (packet ADOPT, milestone M0; not part of either checker's interface):
  `examples/python/entry_workflow.py` and `rust/oscint-cert/examples/entry_workflow.rs` run the consumer guide's
  workflow end to end (a CERTIFIED `lattice-envelope`, the gated `hop-entry` answered UNRESOLVED, and the refusals of
  a non-Hermitian stencil, a float input and a wrong pin), keep the raw bytes with their SHA-256 sums, and check the
  same certificates with the other language's checker. Correction to the consumer guide, step 4: the two checkers'
  recomputed enclosures differ in their end points by design (each computes its own); what must agree is the status,
  the certificate digest and the statement, and the enclosures must intersect.
- Workflow facade, experimental (packet ADOPT, milestone M1, first slice, with the decisions of its review rounds 2
  and 3; owner decision 8 of 2026-11-30; Python only, not exported from `oscint_cert`, no existing signature changed,
  standard library only): `python/oscint_cert/model.py` (exact, validated, immutable model types: `ExactRational`
  with no float, bool or Decimal input and three caps, in this order: a numeral given as text of more than 100
  characters is refused before any integer is built, a numerator or denominator of more than 100 digits is refused
  by comparison before any conversion to text, and a value whose canonical numeral has more than 100 characters, the
  contract's input budget, is refused at construction; `Site`; a Hermitian `InfiniteStencil` whose missing opposite
  is refused and never completed; the distinct boundaries `Infinite`, `Periodic` and `OpenBox` of which only the first
  reaches the producer; and the explicit sign conversion `from_physical_hamiltonian`, h = −h_phys, the only way to
  record the label "negated-physical") and `python/oscint_cert/workflow.py` (`prepare_entry`, a `TrustContext` made
  only by `PinnedRegistry.from_bytes` with an expected SHA-256 and `PinnedAcceptance.from_bytes`, `execute_entry`
  running the producer and then the checker on the identical bytes, which must be a certificate of the request, in
  process or behind `worker.check_in_worker` without re-running the check in the parent; a disjoint outcome type of
  which only `Verdict` carries a status, with bindings that only the facade derives and outcome and binding types
  that cannot be subclassed; a worker verdict must also name the request's kind and, under contract 0.3, have an
  `accepted` coherent with its status; the sequential `execute_many` with budgets, `NotRun` and `FacadeError`, which
  never loses an item; the advisory `plan_entry`; and the evidence capsule `oscint-run/1` with `write_capsule`,
  which derives a `Verdict`'s binding again from its own result and checks its certificate digest and verdict bytes
  against that result, and `verify_capsule`, which binds a capsule's certificate to its request, validates every key
  of `run.json`, reports a recorded transport-failure whose certificate replays in process to a verdict (a recorded
  worker-limit, which depends on the worker's resources, stays a claim checked for form), and reads the directory
  through one descriptor). Tests `python/tests/test_workflow.py` (in CI's unittest line), example
  `examples/python/workflow_capsule.py`, section "Workflow facade (experimental)" of `python/README.md`. Nothing
  published, tagged or released; the Rust side waits for acceptance.
- `python/oscint_cert/worker.py` (additive: no field or parameter removed or renamed). Every behaviour change of
  `check_in_worker`: the child sets its own address-space and CPU limits by a bootstrap (`python -I -c`) instead of a
  `preexec_fn` in the parent, which is unsafe in a multi-threaded parent; so RLIMIT_AS is now set after the interpreter
  has started (its start-up can no longer fail on the limit; the limit still counts the memory the interpreter already
  holds, and applies from the import of the checker on), and the parent no longer imports `resource`; limits that cannot
  be set end the child with exit code 71, reported as `crash`, where the `preexec_fn` raised `SubprocessError` in the
  parent; a `float` `memory_bytes` is accepted (truncated to an int), where the `preexec_fn` raised; standard output and
  standard error are read with a bound while the child runs (the child is killed once its output passes `STDOUT_CAP`,
  reported as `crash` with `stdout` None, instead of the cap being checked after everything was read; of standard error
  only the last 64 KiB are kept while it runs); a printed verdict counts only with the exit code of its status (else
  `memory` when standard error names a MemoryError, else `crash`); a MemoryError while the child imports the checker
  (exit code 72) is `memory`, no longer `crash`; an exit code 3 whose standard error names a MemoryError is `memory`, no
  longer `transport`; the CPU-time limit (SIGXCPU) is `timeout`, no longer `crash`; `WorkerOutcome` has a new field
  `stdout`, the raw standard output (default None; also kept for a timeout). `python/oscint_cert/api.py`:
  `make_certificate` now finds a Python float in every `Mapping` and every non-text `Sequence` of its inputs
  (`FloatInputError`, a `ProducerError`, as documented), not only in dicts, lists and tuples; the search is bounded
  (more than 2^20 values is a `ProducerError`), and any exception raised while the inputs are traversed (by a custom
  container, a key's repr, ...) is a `ProducerError` naming its type, never the raw exception.
- Certificate checkers 0.5.0 (Python `oscint_cert`, Rust `oscint-cert`; development versions, not published):
  certificate contract 0.3 revision 1 (`docs/contract/certificate-v0.3.md`, frozen at 5494117), opt-in. The verdict
  format follows the certificate's `format` alone; `--acceptance`, `--expect-acceptance-sha256` and `--require-format
  0.3` bind a pinned acceptance manifest to the pinned registry (rules 6 to 8: pinned registry, acceptance for
  theorem-bearing kinds, the activation gate); `hop-entry`'s activation is a source constant, false in both. The two
  implementations were written independently from the frozen page and its 136-row fixture matrix
  (`docs/contract/certificate-v0.3-fixtures.tsv`, fixtures by a deterministic generator): the 126 rows that both
  command lines take agree with the matrix and with each other (`python/tests/differential_v03.py`, PASS). Contracts
  0.1 and 0.2 behave as in 0.4.1 apart from the version (legacy differential: 1562 certificates, 0 disagreements).
- The half-depth backend `taylor_numerator_split` in both checkers (identical numbers to the direct recurrence on
  every test; used by no verdict, which waits for batch SPLIT to be proved and accepted), and
  `python/oscint_cert/worker.py`: `check_in_worker` runs the checker in a child process with a deadline and an
  address-space limit outside the core (kinds of outcome: verdict, transport, timeout, memory, crash).
- Target-cone recurrence for `hop-entry` outside the conformance envelope, both checkers (study ADOPT-R22, reviewed by
  a fresh context, ADOPT-R22R: 0 BLOCKER, 0 MAJOR). The Gaussian-integer walks are formed in full for the first
  `⌈N/2⌉` steps and then only on the sites from which the target is reachable in the remaining steps; this gives the
  same numerator `A_N(x)` by the defining recurrence alone (no Hermitian condition, no SPLIT identity). The site
  budget is now `ρ_⌊N/2⌋ · max(1, |S|) · max(1, N)` with `ρ_j` the number of sites within `j` live hops of the
  target, checked before anything is built, outside the envelope only; the constants are unchanged (Python 2·10^7,
  Rust 4.096·10^7). Every input decided before is decided with the same numbers; the 22 outside-envelope inputs that
  0.4.1 left UNRESOLVED are decided again; on the 218-input sweep of session 20 Python decides 130 (was 77) and Rust
  141 (was 87). The envelope path is unchanged; both differentials are unchanged.
- `tools/acceptance.py` (producer side only; no manifest committed and nothing in force; `docs/acceptance/README.md`).
- Bitcoin anchors (`docs/lessons.md` rule 21): the 23 stamps from 2026-11-19 to 2026-11-30 had no upgraded
  OpenTimestamps proofs; `make anchors` anchored all of them (`anchors/ots/`; 108 of 108 proofs checked at two
  explorers, 0 pending). The three stamps made later on 2026-11-30 were anchored on 2026-12-01 (114 of 114 checked,
  0 pending). The stamp directories are unchanged.

### Process and tooling (session 18)

- Fail-closed inventories: `tools/src/bin/replay.rs` and `tools/src/bin/guard.rs` fail on a missing directory, a
  listing or entry error, a non-UTF-8 name, a duplicate or an empty module list; `tools/oscint_check.py` fails on a
  listing error, a missing `OscInt` tree and a nonzero `lake env lean` exit even after `OSCINT-` lines. Controls:
  `tools/test_oscint_check_failclosed.py` (5 of 7 fail on the old checker, 0 on the new), run by CI's push-gate step.
- Certificate checkers (first part of the session; contract v0.1 rev3 unchanged at that point): Python `oscint_cert` 0.2.2 fixes the parser defects INT-01 to
  INT-04 and INT-07 of the session-18 packet (reproduced on 0.2.1: a malformed field anywhere is now REJECTED, as in
  Rust); Rust `oscint-cert` 0.2.1 replaces a quadratic duplicate-key check; each gains a library API, and the two stay
  independent implementations (neither calls the other). `python/tests/differential.py` exits nonzero on any disagreement or defect; two
  known status disagreements remain open for owner decision (`docs/decisions/2026-11-29-certificate-open-questions.md`;
  `docs/contract/certificate-v0.md` §6). Review: `review/2026-11-29-engineering-review-answers.md`.
- `ci.yml`: the checker step runs the Rust tests and release build, both Python suites and the differential, and fails
  on a nonzero differential exit; the push-gate step runs the fail-closed controls.
- Researcher quickstart `docs/researcher-quickstart.md` and the README navigation table (hygiene overlay, reconciled).

### Process and tooling (session 18, second part)

- Certificate contract 0.2 (`docs/contract/certificate-v0.2.md`): revision 1 from the owner's five approved
  decisions (Unicode scalar values, two-numeral conditions from the text, `kind` null for unknown kinds, computation
  failures UNRESOLVED, transport limits of 1 MiB and 8 MiB read as at most limit + 1 bytes, depth 32, at most 64
  reasons of 512 characters), with errata after the engineering review; revision 2 adds the kind `hop-entry`
  (section 8), gated: never CERTIFIED until HOP-E has passed the acceptance protocol and the owner has decided the
  acceptance-provenance design.
- Python `oscint_cert` and Rust `oscint-cert`: 0.3.0 (contract 0.2 revision 1) and 0.4.0 (the gated kind
  `hop-entry`, producer and checker), written by two separate implementers from the contract alone; Python: no
  public function takes a statement map with a caller-supplied hash or pin, `PinnedRegistry` and `CheckResult` are
  made only from hashed bytes (E-6, M-1, M-2); Rust: the checking machinery is private, no public item can forge a pin
  or a hash (five forgeries of 0.2.1 closed). The trust boundary is stated in each README: no protection against
  malicious code in the same process.
- `python/tests/differential.py`: expected statuses (and kinds) independent of agreement; the two rev-3 disagreement
  classes as permanent cases; transport limits; hop-entry cases and cross make/check pairs.
- Fail-closed trust-chain tools: `commit`, `challenge`, `stamp`, `statements`, `guard`, `audit`, `replay`,
  `verify_all`, `oscint_check.py`, Makefile `stamp-verify`; controls E-3, E-5 and `tools/test_makefile_failclosed.py`.
- `make docs-check` gains the check "readme" (the README's counts against the statement list and STATUS).
- REP-B: a bounded worker pool for the per-module replay step (`OSCINT_REPLAY_JOBS`, Makefile `JOBS`; default 1),
  qualified on the real workload for equivalence, fault injection and isolation, not for memory
  (`docs/replay/2026-11-29-REP-B-equivalence.txt`); sequential remains the default.
- Design for the owner: `docs/design/2026-11-29-acceptance-provenance.md`.
- Engineering review of hop-entry 0.4.0 and REP-B (`review/2026-11-29-hop-entry-repb-review-answers.md`): no
  HIGH; the checkers' pages, docstrings and one test's text corrected where they still said HOP-E has no proof in
  the shipped list (there the gate alone stands); budgets outside the envelope, the Makefile's environment `JOBS`
  and three NIT recorded open.

### Process and tooling (session 17)

- `tools/push_gate.py` fails closed: paths from rename-free diffs and from every commit of the range, every git
  failure exits 4, `--run` refuses a dirty tree and index entries hidden from `git status`, and a `--pre-push` mode
  implements Git's pre-push protocol for one fast-forward branch update. `tools/pre-push-hook.sh` is a wrapper a
  user may install by hand; nothing installs it. Tests `tools/test_push_gate.py`, run by CI's `tools` job. Review:
  `review/2026-11-28-push-gate-review-answers.md`. CI remains the authority; no server-side check changes.
- Compiled witnesses for planted controls that the stamped ledgers had as NOT DETECTED or owed: K2's F-a
  (`docs/replay/plants/2026-11-28-K2-F-a-witness/`), LOC2's L-i and A5U's A-2
  (`docs/replay/plants/2026-11-28-owed-A-2-L-i/`); the stamped ledgers are not edited.
- CI time limits (owner approval 2026-11-28): `ci.yml` job `consumer` 90 → 180 minutes, `verify.yml` job `replay`
  75 → 120 minutes, each with its measured timings in a comment. No step, check or negative control changes.

### Added

- `examples/consumer/ConsumerStationaryLeading.lean`: the leading term with the remainder written out, and the
  Gaussian at `λ = 4`.

## v0.7.0 — 2026-11-20

A minor release (prepared; the owner publishes). Before 1.0.0 a minor release may change statements; this one changes
no existing statement's text, commitment or stamp. It adds 21 statements (batches PA, KL, FR, VC2 and HW), all proved
and machine-checked as stated, so all 86 statements are. It also carries the corrections that followed an external
review, a fix of the replay driver, and attribution inside the files, with one compatibility note for downstream
users (section "Attribution" below). Statement fidelity has been reviewed by AI referees, among them one of a
different model family, not yet by a human expert.

### Statement changes

Batch PA (`OscInt/Statements/PeriodicAnalytic.lean`, stamp `stamps/20261116T130956Z-276d8d7f9605`): three new entries,
- PA-C `FourierCoeffStripStatement` (`proved_by` `OscInt.API.fourierCoeffStrip`);
- PA-T `TrapezoidalRuleStatement` (`proved_by` `OscInt.API.trapezoidalRule`);
- LC-1 `LatticeKernel1LightConeStatement` (`proved_by` `OscInt.API.latticeKernel1LightCone`).

Batch KL (`OscInt/Statements/KusminLandau.lean`, same stamp): three new entries,
- KL-D `KusminLandauStatement` (`proved_by` `OscInt.API.kusminLandau`);
- KL-C `KusminLandauTwoOverPiStatement` (`proved_by` `OscInt.API.kusminLandauTwoOverPi`);
- KL-F `KusminLandauDerivStatement` (`proved_by` `OscInt.API.kusminLandauDeriv`).

Batch FR (`OscInt/Statements/FiniteRing.lean`, stamp `stamps/20261116T205833Z-0748dde3c341`): seven new entries,
the Schrödinger group on a ring of N sites and on an open chain of M sites,
- FR-K `RingKernelStatement` (`proved_by` `OscInt.API.ringKernelSolves`);
- FR-U `RingUniqueStatement` (`proved_by` `OscInt.API.ringUnique`);
- FR-S `RingCosetSumStatement` (`proved_by` `OscInt.API.ringCosetSum`);
- FR-P `RingFiniteSizeStatement` (`proved_by` `OscInt.API.ringFiniteSize`);
- FC-K `ChainKernelStatement` (`proved_by` `OscInt.API.chainKernelSolves`);
- FC-U `ChainUniqueStatement` (`proved_by` `OscInt.API.chainUnique`);
- FC-P `ChainFiniteSizeStatement` (`proved_by` `OscInt.API.chainFiniteSize`).

Batch VC2 (`OscInt/Statements/SecondDerivSharp.lean`, stamp `stamps/20261116T222541Z-5b72549117b1`): four new
entries, the second-derivative van der Corput bound with its sharp constant sup A (numerically 3.3643…; in Lean
3.35 < sup A ≤ 7/2),
- VC2-S `SecondDerivSharpStatement` (`proved_by` `OscInt.API.secondDerivSharp`);
- VC2-A `SecondDerivAttainedStatement` (`proved_by` `OscInt.API.secondDerivAttained`);
- VC2-N `Vdc2ProfileBoundStatement` (`proved_by` `OscInt.API.vdc2ProfileBound`);
- VC2-K `SecondDerivSevenHalvesStatement` (`proved_by` `OscInt.API.secondDerivSevenHalves`).

Batch HW (`OscInt/Statements/HadamardWalk.lean`, stamp `stamps/20261116T225756Z-5792039264f0`): four new entries,
the Hadamard walk on the line with explicit and not sharp t^{−1/3} bounds,
- HW-R `HadamardKernelStatement` (`proved_by` `OscInt.API.hadamardKernelFormula`);
- HW-K `HadamardKernelBoundStatement` (`proved_by` `OscInt.API.hadamardKernelBound`);
- HW-D `HadamardDecayStatement` (`proved_by` `OscInt.API.hadamardDecay`);
- HW-L `HadamardDispersiveStatement` (`proved_by` `OscInt.API.hadamardDispersive`).

`stamps/statements.json` has 86 entries against 65 at v0.6.0: 21 new, all with a proving theorem. No
existing statement's text, file, commitment or stamp changed. The twenty-one of batches PA, KL, FR, HW and VC2 are
proved in Lean, post-proof reviewed, and machine-checked as stated since the isolated replay of fafd5b8 on
2026-11-19 (`docs/replay/2026-11-19-session13-verify-all.txt`: RESULT PASS, six kernels, all 23 comparator
configurations; a clean-runner run of `verify.yml` on the same commit also passed). The seven of batch FR use
lemmas of batch PA; HW-K, HW-D and HW-L use S1.2 and S1.3; HW-R, HW-D and HW-L use thirteen lemmas of the first HW
sanity layer and one of the sanity layer of batch GD (`docs/STATUS.md`, "Batch HW, what the rows rest on"); VC2-K
uses four lemmas of batch S1 (the amplitude transfer, the mean value inequality, two on `HasDerivOn`).

### Proofs

Statement-first, as before: frozen and stamped, sanity layers with planted controls, blind pre-proof reviews
(answers stamped `stamps/20261116T152412Z-9c9a8767b806`), routes `docs/proof-PA.md` and `docs/proof-KL.md` with
blueprints and assemblies compiled before any part, one route referee per batch
(`review/2026-11-16-PA-KL-route-answers.md`), then the parts by proof agents. Batch FR the same way: blind
pre-proof reviews (`review/2026-11-16-FR-pre-proof-answers.md`, answers stamped
`stamps/20261116T225756Z-5792039264f0`), route `docs/proof-FR.md`, route referee
(`review/2026-11-16-FR-route-answers.md`), five parts by five proof agents, post-proof reviews
(`review/2026-11-17-FR-post-proof-answers.md`). Batch HW: blind pre-proof reviews
(`review/2026-11-17-HW-pre-proof-answers.md`, answers stamped `stamps/20261117T010311Z-a93c4e1e44f7`), route
`docs/proof-HW.md`, four parts by four proof agents launched together with the route referee
(`review/2026-11-17-HW-route-answers.md`), post-proof reviews (`review/2026-11-17-HW-post-proof-answers.md`).
Batch VC2: blind pre-proof reviews (`review/2026-11-17-VC2-pre-proof-answers.md`, answers stamped
`stamps/20261117T010311Z-a93c4e1e44f7`), route `docs/proof-VC2.md`, six parts by six proof agents launched together
with the route referee (`review/2026-11-17-VC2-route-answers.md`), post-proof reviews
(`review/2026-11-19-VC2-post-proof-answers.md`). A proof on paper of batch VC2 is older than its freeze. Lead, referees and provers are AI agents
of one model family.

### Process and tooling (owner decisions of 2026-11-16)

- `tools/push_gate.py` (`make push-gate`): which checks a push needs, from the paths it changes; a status claim
  counts as code (`docs/lessons.md`, rule 18).
- `tools/replay_preflight.py`: disk preflight for `make verify-all` (footprint not yet on disk plus 5 GB, replacing
  the fixed 15 GB floor) and a watcher for free space and foreign Lean processes (rule 7).
- `tools/check_docs.py`: a STATUS row with a proving theorem says "proved in Lean" until a replay is recorded and
  "machine-checked as stated" only after; both directions enforced (rule 20).
- `tools/ots_anchor.py` (`make anchors`) and `anchors/ots/`: Bitcoin anchors of the stamps' OpenTimestamps
  proofs as upgraded copies, the stamp directories untouched (27 stamps and 54 proofs when the tool was added; 31 of
  the 32 stamp directories by 2026-11-17, the stamp of 2026-11-19 pending), checked at two block explorers (rule 21).
- A draft pull request for the working branch, so that CI runs on every push.

### Added

- Tools, experimental and not published: the certificate contract `docs/contract/certificate-v0.md`, a Python
  checker `python/oscint_cert/` and an independent Rust checker `rust/oscint-cert/`.
- A registered, not run, protocol for a continuous-time quantum walk on a qubit chain
  (`docs/prereg/2026-11-16-CTQW-chain.md`, `experiments/ctqw-chain/`).
- `docs/design/unlock-map.md`, `docs/funding/` (a draft application package), `docs/design/batch-FR-draft.md` (the
  design draft of batch FR, kept as written; the batch itself is frozen and proved, see above).
- `examples/consumer/ConsumerSecondDerivSharp.lean`: from VC2-S and VC2-N, the bound (7/2)/√λ for `∫ e^{if}` when
  f′ increases at rate λ, and for every partial integral of the Fresnel phase e^{iλx²/2}.
- `examples/consumer/ConsumerHadamardWalk.lean`: from HW-D, a bound for each amplitude and for the probability at a
  site of the Hadamard walk started at one site in a unit state (probability at most 2 (39 √2 t^{−1/3})² =
  6084 t^{−2/3}, t ≥ 1; far from sharp, as the constants are: below the trivial bound 1 only for t > 474552).
- `examples/consumer/ConsumerFiniteRing.lean`: the two finite-size bounds at η = 1 and the closed-form propagator of
  the chain of two sites, from the seven theorems of batch FR.
- `examples/consumer/ConsumerPeriodicAnalytic.lean`, `examples/consumer/ConsumerKusminLandau.lean`: unconditional
  uses of the six new theorems (normalised Fourier coefficients, a stopping rule for the trapezoidal rule, the light
  cone at one e-folding per site, exponential sums with a linear phase); compiled by `make quick`.

### Release tooling and presentation (2026-11-20)

- The first practice run of `release-candidate` for this release passed every verification job and stopped at the
  release body: the notes had no `## Publishing` section, which `tools/publish_release.sh` cuts the body at. The
  section is added, and `tools/release_preflight.sh` now checks, before the replay, that the body can be cut from
  the notes (three more planted defects in its self-test: 31).
- `README.md` is restructured for reading: a summary table, a short table of results by area with their entry
  theorems, a quick start, the trust chain as six steps; the row-by-row status table, the replay history and the
  details of the downstream check are kept, folded. No claim, count or pin changes. `docs/README.md` gains a
  "Where to start" table.

### External review and corrections (2026-11-19)

- Five reviews of the session-13 batches by an AI system of another model family, run by the owner (it could not
  run Lean): all 21 statements faithful to their prose, true by the reviewer's own arguments, routes sound; no
  finding against a statement or a proof. Its findings against records, tools and process were each checked and
  are answered in `review/2026-11-19-{VC2,PA,FR,KL,HW}-external-review-answers.md`.
- **Replay driver** (`tools/src/bin/replay.rs`): the scan of checker output for PANIC/error/problem could be
  switched off for a whole step by a checker's success phrase, and acceptance was matched as a bare substring. Both
  fixed, with regression tests; the driver now keeps the raw output of every step. A rerun of the replay step with
  the corrected driver found no output on which the old and the corrected rule differ
  (`docs/replay/2026-11-19-lean-replay-fail-closed.txt`).
- Records corrected by dated clarifications and errata, never by rewriting: a false clarification of KL-F (the empty
  sum), the HW maximum 1.6208 (rounded down; exact integers give 1.620846… at t = 2997), "FC-P is not sharp" (now
  CONJECTURED), two counts in the header of a replay record, readings of the calibration page, two prior-art
  citations (`docs/statements.md`, `docs/calibration.md`, `docs/prior_art.md`).
- Check scripts under `numerics/review/` fail the process on a failed check, test the predicate they describe,
  count proved, undecided and violated comparisons, and need a certified violation for a control;
  `numerics/review/hw_exact_max_checks.py` is new.
- Six docstrings in `OscInt/Front/` corrected (comments only; no statement and no proof changed).
- **Process.** Step 5 of `CONTRIBUTING.md` had not been followed in six batches (sanity-layer MAJORs answered
  without a re-freeze); the owner ratified a one-time waiver, marked on the 23 rows of `docs/STATUS.md`
  (`docs/decisions/2026-11-19-step5-waiver-six-batches.md`). The order sentence of `CONTRIBUTING.md` now reads
  "before any Lean proof of it exists".

### Attribution (owner decision 2026-11-19)

- **Compatibility note for downstream users.** Every file under `OscInt/Statements/` and `Challenge/` now ends with
  a fixed attribution block (author, licence). The pin of a statement file is on the bytes before the block;
  `stamps/statements.json` keeps the SHA-256 values it had. `tools/oscint_check.py` of this release strips the block
  before hashing; **a copy of the checker from v0.6.0 or earlier reports every statement file as edited** and must
  be replaced by the one shipped with the release. Commitments and challenge exports are unchanged
  (`docs/decisions/2026-11-19-attribution-blocks.md`).
- An SPDX header on every living document and source file that had none; a fixed attribution block at the end of
  199 records, with a recorded check that nothing else changed (`tools/attribution_blocks.py`,
  `docs/replay/2026-11-19-attribution-blocks.txt`); a `COPYRIGHT` file in each plant-run directory.
- `NOTICE` (the attribution file of section 4(d) of the Apache License 2.0) and `make sbom` (an SPDX bill of
  materials listing every file with its copyright text, licence and checksum).

## v0.6.0 — 2026-11-15

A minor release. Before 1.0.0 a minor release may change statements; this one changes no existing statement's text,
file, commitment or stamp. It sets `proved_by` for the four statements of batch LS, which were stated, frozen and
reviewed in v0.5.0 and are now proved and machine-checked as stated (`docs/policy.md`: `null` → a theorem is a minor
change), and adds the two statements of batch D4U, stated, frozen, reviewed, proved and machine-checked as stated
since v0.5.0. All 65 statements are now machine-checked as stated (`docs/STATUS.md`). Compared with the v0.5.0 tag on
2026-11-14, field for field, the changes in `stamps/statements.json` are these four `proved_by` fields and the two new
entries;
`tools/oscint_check.py` is byte-identical to v0.5.0's. Toolchain `leanprover/lean4:v4.35.0` and Mathlib
`56a005855ea17e0b0958f73ec801ae140b0a1679`, both unchanged. Release notes and pins: `docs/release-notes/v0.6.0.md`.

### Statement changes

Batch LS (`OscInt/Statements/LatticeGroup.lean`, stamp `stamps/20261112T215742Z-d18e0780abdb`, unchanged): `proved_by`
goes from `null` to a theorem for
- LS-E `LatticeSchrodingerExistsStatement`: `OscInt.API.latticeSchrodingerExists`;
- LS-K `LatticeSchrodingerKernelStatement`: `OscInt.API.latticeSchrodingerKernel`;
- LS-D `LatticeSchrodingerDispersiveStatement`: `OscInt.API.latticeSchrodingerDispersive`;
- LS-D′ `LatticeSchrodingerDecayStatement`: `OscInt.API.latticeSchrodingerDecay`.

Batch D4U (`OscInt/Statements/D4Uniform.lean`, stamp `stamps/20261115T122915Z-33c56db38f65`): two new entries,
- S4.2U `D4LimitUniformStatement` (`proved_by` `OscInt.API.d4LimitUniform`);
- S4.2O `D4LimitOffsetStatement` (`proved_by` `OscInt.API.d4LimitOffset`).

No other entry changed.

### Proofs

Batch LS: proved in Lean on 2026-11-14
(`OscInt/Front/LatticeGroup{Op,Exp,Unique,Stencil,FourierStencil,Series,Conv,Bound,Envelope,Final}.lean`). The parts
were drafted by an external reviewer with an AI tool and repaired to elaborate by the lead's proof agents with 32
mechanical changes (`docs/replay/2026-11-14-LS-packet-repairs.diff`; disclosure in `docs/prior_art.md`; answers
`review/2026-11-14-external-R4-answers.md`). Isolated replay of 1bc377b:
`docs/replay/2026-11-14-session11-LS-verify-all.txt`. Post-proof reviews: `review/2026-11-14-LS-post-proof-answers.md`.
Isolated replay of 35dc5c0, after the post-review Lean changes (docstrings, one import, the local lemma `box_volume`):
`docs/replay/2026-11-14-session11-LS-final-verify-all.txt`, comparator-LS accepted by six kernels.

Batch D4U: stated, frozen and stamped (33c56db), blind-reviewed (answers `review/2026-11-15-D4U-pre-proof-answers.md`,
review stamp `stamps/20261115T133952Z-9e9c6245f582`), route `docs/proof-D4U.md` (route referee SOUND), proved in Lean
(`OscInt/Front/D4Uniform{Assembly,Parts,Modulation,Final}.lean`), post-proof reviews answered
(`review/2026-11-15-D4U-post-proof-answers.md`). The question, a hand proof and Lean drafts of the same shape came from
an external research packet, disclosed (`review/2026-11-15-D4U-packet-answers.md`). Isolated replay of 720363d: `docs/replay/2026-11-15-session12-D4U-verify-all.txt`.

### Added

- `examples/consumer/ConsumerD4Uniform.lean`: unconditionally, the D4 limit along offsets that move with t (lattice
  rounding) with the closed-form constant, and the eventual lower bound it gives through the sharpness lemma SH.

- `OscInt/Front/D4UniformSanity.lean`: sanity theorems through the D4U statement constants, with a family that is not
  finite-dimensional, bites, and planted controls (`docs/replay/2026-11-15-D4U-sanity-plants.txt`).
- `numerics/review/d4u_interface_checks.py`.
- `examples/consumer/ConsumerLatticeSchrodinger.lean`: unconditional time derivatives of the LS kernel at `t = 0`.

### Release pipeline

The v0.5.0 release was tagged while the push run of `ci.yml` on its commit had been cancelled at a timeout, and its
pins pull request needed a hand fix. After an audit of the release pipeline:
- `release-candidate.yml` also runs `ci.yml` (made callable) on the release commit, so docs-check, `make quick`, REUSE,
  the `CITATION.cff` schema, actionlint and the downstream consumer gate the release.
- New `tools/publish_release.sh`: the owner's single publishing command. Before anything is public (Zenodo mints a
  permanent DOI on publishing) it checks the candidate run, the exact asset set, `SHA256SUMS`, that the assets equal
  the files of the release commit, that the release body is the one built from that commit's notes (the candidate run
  builds it with the same function), each attestation pinned to `release-candidate.yml` on `main` for that commit,
  and that no release exists and any tag is annotated and points at the commit; then it tags, creates the release as
  a draft, checks the draft's assets and publishes it. `--dry-run` stops before the tag; `--self-test` plants 12
  defects.
- `tools/release_preflight.sh` now compares the release with the previous tag: the version is greater, a patch leaves
  `stamps/statements.json` byte-identical, from 1.0.0 a minor only adds entries or sets a `proved_by` that was null,
  and every changed entry's label is named in the notes' and the CHANGELOG's statement changes. It also requires the
  three release dates to agree, every `rev =` in the notes to be the new tag, and every `proved_by` theorem to be
  covered by a comparator configuration (28 planted defects in its self-test, and the previous-tag order).
- `post-release.yml`: attestations are verified with the signer workflow, source ref and commit pinned; the release
  must have exactly the three assets; the downstream check covers every proved statement instead of three; the pins
  step runs only on publishing, can be re-run after a partial failure, and also dispatches `verify.yml`.
- The release candidate's calls of `verify.yml` and `ci.yml` have their own concurrency groups, so they no longer
  queue behind, or get replaced by, the push run of the same commit.
- Earlier, at 43a13fb: the `ci` consumer job's timeout went from 60 to 90 minutes, and the pins step moves every pin
  that docs-check checks (it had missed `docs/downstream.md`).

### Changes

- The v0.5.0 version DOI `10.5281/zenodo.24205167` recorded in `CITATION.cff` and the README.
- Answers to the external R3 packet (`review/2026-11-13-external-R3-answers.md`, with the reviewer's reply and a
  citation check of its application survey; lead's checks `numerics/review/r3_packet_checks.py`) and to the R4 packet
  and W2 addendum (`review/2026-11-14-external-R4-answers.md`; `numerics/review/r4_packet_checks.py`).
  `docs/calibration.md`: the Clopper–Pearson bounds of its table are now rounded outwards (three printed values were
  not bounds; no reading changes).
- `docs/lessons.md` 50: keep a cloud session busy while a detached replay runs; two cut-off replays recorded as
  partial (`docs/replay/2026-11-14-session11-d760beb-partial.txt`, `docs/replay/2026-11-14-session11-1bc377b-partial.txt`).

## v0.5.0 — 2026-11-13

A minor release. Before 1.0.0 a minor release may change statements; this one changes none. It adds 11 statements:
- **seven proved and machine-checked as stated:** batch A3 (S1.k, S5.1, S5.1′), batch LE2 (T0E′, T6E′) and batch HC
  (TdF, TdE′);
- **four stated, frozen and reviewed but not proved:** batch LS (LS-E, LS-K, LS-D, LS-D′), whose `proved_by` is
  `null` in `stamps/statements.json`. Their proofs will come in a later minor release.

There are 63 statements in all, 59 of them machine-checked as stated (`docs/STATUS.md`). The 52 entries of v0.4.0 in
`stamps/statements.json` are unchanged, field for field (compared with the v0.4.0 tag on 2026-11-13). Toolchain
`leanprover/lean4:v4.35.0` and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`, both unchanged. Release notes
and pins: `docs/release-notes/v0.5.0.md`.

### Statement changes

Batch A3 (sessions 8–10): three new statements, frozen, reviewed and **proved**: S1.k (`VdCkStatement`), S5.1
(`CuspBoundStatement`) and S5.1′ (`CuspBoundGenStatement`) in `OscInt/Statements/Cusp.lean`, stamp
`stamps/20261109T201548Z-fcb46d9a6239`; `proved_by` `OscInt.API.vdCk`, `cuspBound`, `cuspBoundGen` (since 93a8a8d);
machine-checked as stated since the isolated replay of 1f7d041 (`docs/STATUS.md`).

Batch LE2 (session 10): two new statements, frozen, reviewed and **proved**: T0E′
(`LatticeKernel1CubeRootStatement`, `OscInt.API.latticeKernel1CubeRoot`) and T6E′ (`LatticeLaplacianCubeRootStatement`,
`OscInt.API.latticeLaplacianCubeRoot`) in `OscInt/Statements/LatticeCubeRoot.lean`, stamp
`stamps/20261110T234417Z-0532b1cf8880`. They imply the frozen T0E and T6E, which are unchanged.

Batch HC (session 10): two new statements, frozen, reviewed and **proved**: TdF
(`HypercubicKernelFactorStatement`, `OscInt.API.hypercubicKernelFactor`) and TdE′ (`HypercubicCubeRootStatement`,
`OscInt.API.hypercubicCubeRoot`) in `OscInt/Statements/Hypercubic.lean`, stamp `stamps/20261112T120616Z-c56beb57ff8c`.

Batch LS (session 10): four new statements, frozen and reviewed, **not proved**: LS-E
(`LatticeSchrodingerExistsStatement`), LS-K (`LatticeSchrodingerKernelStatement`), LS-D
(`LatticeSchrodingerDispersiveStatement`) and LS-D′ (`LatticeSchrodingerDecayStatement`) in
`OscInt/Statements/LatticeGroup.lean`, stamp `stamps/20261112T215742Z-d18e0780abdb`.

### Changes

- Package metadata for v0.5.0 (`lakefile.toml`, `CITATION.cff`, `codemeta.json`, `.zenodo.json`): a new abstract
  covering the cusp and lattice results, and more keywords. README rewritten around what is proved; documentation
  index, decision tree (`docs/which-theorem.md`), ROADMAP and hand-off updated.
- Batch A3 proved in Lean (S1.k, S5.1, S5.1′), from an external packet drafted with an OpenAI model and integrated by
  the lead with five elaboration fixes (`review/2026-11-12-A3-packet-answers.md`); post-proof reviews answered
  (`review/2026-11-12-A3-post-proof-answers.md`); "Parts as proved" in `docs/proof-A3.md`.
- Batch A3 replayed in isolation on 1f7d041 (`docs/replay/2026-11-13-session10-A3-verify-all.txt`): comparator-A3
  accepted by six kernels; S1.k, S5.1 and S5.1′ are machine-checked as stated. A first attempt was stopped by the
  session's two-hour limit on background tasks and is disclosed in the record.
- Batch LS (the free lattice Schrödinger group): statements, sanity layer and planted controls, two blind pre-proof
  reviews (`review/2026-11-12-LS-pre-proof-answers.md`), review stamp; route `docs/proof-LS.md` with nine parts in
  `Blueprint/LatticeGroup.lean` and a compiled assembly, refereed (revision section in the route).
- Answers to the external application-chains dossier (`review/2026-11-13-application-chains-answers.md`): six hand
  propositions and an imaging block bound checked (TRUE, not machine-checked); lead's checks
  `numerics/review/application_chains_checks.py`; four corrections to `docs/applications.md`.
- Consumer example `examples/consumer/ConsumerWhistler.lean`: whistler packet at the inflection of the dispersion (S1.3).
- Partial, non-isolated replay of e814510 kept for the record (`docs/replay/2026-11-12-session10-e814510-partial.txt`).
- Answers to the external research packet on lattice NLS and domain connections
  (`review/2026-11-12-DNLS-packet-answers.md`): kernel-to-group identification, global ℓ² dynamics and explicit
  small-data decay checked (hand proofs, not machine-checked); lead's checks `numerics/review/dnls_checks.py` (record
  `numerics/results-dnls-checks-2026-11-12.txt`).
- Answers to the external R2 packet (`review/2026-11-12-R2-KG-answers.md`): an explicit cube-root bound for the 1D
  discrete Klein–Gordon kernel at every mass, checked (TRUE, not machine-checked) and recorded as a ROADMAP candidate;
  lead's checks `numerics/review/kg_checks.py` (record `numerics/results-kg-checks-2026-11-12.txt`). Addendum after an
  external audit: C* is within a factor below 1.9 of the best universal mass-normalised coefficient (exact check
  `numerics/review/kg_factor_check.py`, record `numerics/results-kg-factor-check-2026-11-12.txt`).
- Batch HC: the hypercubic lattice kernel on ℤ^d factorises, and `|K_d(t, x)| ≤ (8(1 + √7)/3)^d t^{−d/3}` for every
  `d`, `t > 0` and `x`; statement-first, blind-reviewed, routed and refereed, proved in Lean, replayed
  (`docs/replay/2026-11-12-session10-HC-verify-all.txt`); post-proof answers `review/2026-11-12-HC-post-proof-answers.md`.
- Consumer examples `examples/consumer/ConsumerColdPlasma.lean` (cold-plasma transverse waves, `τ^{−1}` uniformly in the
  observation point) and `examples/consumer/ConsumerPhaseMixing.lean` (phase mixing of free streaming).
- Scoping `docs/design/dnls-scoping.md`: small-data decay for the discrete NLS from TdE′ (not a commitment).
- Numerical interface check `numerics/review/hc_interface_checks.py` (record
  `numerics/results-hc-interface-checks-2026-11-12.txt`).
- Batch LE2: the cube-root bound `|∫_{−π}^{π} e^{i(t cos k + ξk)} dk| ≤ 8(1 + √7)/3 · t^{−1/3}` for every `t > 0` and real
  `ξ`, and its 2D form; useful from `t ≈ 3.70` instead of 518 and 1321. From an external reviewer's hand proof
  (AI-use disclosure in `docs/prior_art.md`), re-derived, blind-reviewed, routed and refereed, proved in Lean, replayed
  (`docs/replay/2026-11-11-session10-LE2-verify-all.txt`).
- Answers to the external follow-up submissions (`review/2026-11-10-external-followup-answers.md`): the cube-root bound,
  the QWZ critical-mass results (candidate evidence), and the photonic and plasma application studies.
- Consumer example `examples/consumer/ConsumerPhotonLattice.lean`: single-photon transition probabilities on a
  cosine-band lattice, nontrivial from `2κt ≥ 4` with T0E′.
- Batch A3 statement-first phase: sanity data and planted controls, two blind pre-proof reviews (FAITHFUL, TRUE),
  reviews stamped (`stamps/20261109T214121Z-47c1360ccd6f`).
- CENSUS (ROADMAP I1): specification and registration, both DRAFT; exact spec checks 39/39
  (`numerics/results-census-spec-2026-11-10.txt`); control K-QWZm and a sealed held-out set added before registration;
  revised after the spec-fidelity referee (`review/2026-11-10-CENSUS-spec-answers.md`), with the machine-readable corpus
  `numerics/census/corpus.json`.
- External reviews, answered item by item with independent checks (the reviews themselves are not recorded, owner
  privacy rule; answers `review/2026-11-10-external-*-answers.md`); `docs/prior_art.md` marks S1.k anticipated.
- ROADMAP: industry programme (I0–I7), dimension-generic track (I3a, I3b), gated candidate list.

## v0.4.0 — 2026-11-09

DOI [10.5281/zenodo.24088811](https://doi.org/10.5281/zenodo.24088811) (all versions:
[10.5281/zenodo.24021328](https://doi.org/10.5281/zenodo.24021328)). Release commit 87a418a, verified by
`release-candidate` run 42567796580 (full replay); the Zenodo archive embeds that commit and its `stamps/statements.json`
and `tools/oscint_check.py` match the release pins.

### Statement changes (batch LE, session 7)
No existing statement changed. Added (`OscInt/Statements/LatticeExplicit.lean`, stamp
`stamps/20261108T160847Z-4a183530559f`, reviews stamped at `stamps/20261108T164514Z-c91a9a8bb0b6`): T0E
`LatticeKernel1ExplicitStatement`, T6F `LatticeKernelFactorStatement`, T6E `LatticeLaplacianExplicitStatement`
(48 statements). Proof status: `docs/STATUS.md`.

### Statement changes (batch VT, session 7)
No existing statement changed. Added (`OscInt/Statements/Vector.lean`, stamp `stamps/20261108T235416Z-961cebc296ef`,
reviews stamped at `stamps/20261109T002419Z-45505299011a`): GD-C-V `GlobalDecayCritVecStatement`, GD-V
`GlobalDecayVecStatement`, GD-F-V `GlobalFoldVecStatement`, GD-N-V `GlobalNondegVecStatement` (52 statements).

### Batch VT (new)
- The global decay estimates GD-C, GD, GD-F, GD-N for amplitudes with values in any complex Banach space `E : Type`
  (matrices, ℂⁿ, ℓ^∞, operators), with the scalar constant, proved by duality (Hahn–Banach); a universe-polymorphic
  transfer lemma `OscInt.VectorAux.transfer`. Consumer example `examples/consumer/ConsumerVector.lean`.
- Not met: the owner's VV acceptance test (a non-separable two-band model end to end). The QWZ m = 3 candidate failed its
  decay check and has exact cusp points (erratum, `docs/design/vector-amplitudes.md` §6).

### Batch LE and session-7 records
- Explicit constants: |I(t, ξ)| ≤ 24·2^{1/4} t^{−1/2} + 36·2^{1/6} t^{−1/3} for the 1D lattice kernel (from S1.2, S1.3),
  the factorisation K(t, x) = I(t, x₁) I(t, x₂), and |K(t, x)| ≤ (A+B)² t^{−2/3} ≈ 4754 t^{−2/3} for t ≥ 1. Honest but
  weak: they beat the trivial bounds only for t > 518 and t > 1321. Consumer example
  `examples/consumer/ConsumerLatticeExplicit.lean`.
- Disclosure: T6 and T6L are classical (the 2D kernel factorises into 1D Bessel kernels; Landau's bound; the
  Cauchy–Watson asymptotic), `docs/prior_art.md`.
- `docs/policy.md`: the owner's deferral of a human expert review, with its wording rule, calibration plan and triggers.
- Batch VV groundwork: design `docs/design/vector-amplitudes.md` (duality route); pre-registered classification
  (`docs/prereg/2026-11-08-VV-classify.md`) reported the QWZ band at m = 3 as nondegenerate-or-fold everywhere; that was a
  grid artifact (erratum, `docs/design/vector-amplitudes.md` §6: four exact cusp points), and its decay check failed
  (t^{−2/3} observed). m = 1, 0.5 and the triangular lattice have cusps. No VV acceptance model yet.
- Tools: `stamp verify-every` verifies every stamp directory (review stamps included) and writes nothing into
  `stamps/`; CI installs `reuse`/`cffconvert` hash-locked (`tools/requirements-ci*.txt`); a GD-N sanity datum smooth
  only on U (`OscInt/Front/GlobalNondegLocalSanity.lean`).

### Statement changes (batch GD, session 6)
Against v0.3.0 and front-end batch 3: **no existing statement changed** (stamped files unchanged; `make commit` against
the pinned stamps). Added (`OscInt/Statements/Global.lean`, stamp `stamps/20261108T094842Z-edf7787a2845`, reviews
stamped at `stamps/20261108T102629Z-8c8d7b090adb`): GD-C `GlobalDecayCritStatement`, GD `GlobalDecayStatement`, GD-F
`GlobalFoldStatement`, GD-N `GlobalNondegStatement`, SH `SharpnessStatement`, T1 `TorusUnfoldStatement`, T6
`LatticeLaplacianDecayStatement`, T6L `LatticeLaplacianLimitStatement` (45 statements). Proof status: `docs/STATUS.md`.

### Batch GD (new)
- Global decay from a local classification: a phase smooth on an open set gives `m^{-2/3}` uniformly over a compact
  set of linear terms when its critical points for those terms (in a compact set, outside finitely many D4 points) are
  nondegenerate or folds (GD-C), and over all linear terms when every point outside the D4 points is (GD); `m^{-5/6}` and `m^{-1}` over all linear terms
  without D4 points or without degenerate points.
- The sharpness lemma (a limit with nonzero constant gives a matching lower bound and excludes faster rates).
- The torus unfolding weight, the 2D lattice-Laplacian dispersive estimate `t^{-2/3}` uniformly in `x ∈ ℤ²`, and its
  diagonal leading term with the constant `Γ(1/3)² 48^{1/6}/√3` (the D4 constant of the umbilic at (π/2, π/2), and
  also the classical Cauchy–Watson Bessel constant: the kernel factorises, `docs/prior_art.md`); consumer example
  `examples/consumer/ConsumerLattice.lean` (ℓ¹ → ℓ^∞ estimate, sharpness, GD on x³ + y³).
- Sanity theorems through all eight constants with 15 planted controls before any proof
  (`docs/replay/2026-11-08-GD-sanity-plants.txt`); numeric pre-registration of the classification and of the
  lattice limit (`docs/prereg/2026-11-08-P1-classify.md`, PASS).

### API, docs and tooling (session 6)
- `docs/api.json`: machine-readable index of every statement (frozen Lean text, plain-word hypotheses and conclusion,
  rate, uniformity, smoothness, see-also, helpers, conventions) generated by `tools/gen_api.py` from
  `stamps/statements.json`, the statement files and `docs/api/annotations.json`; `examples/api/Snippets.lean` compiled in
  `make quick`; drift fails `make quick` (`make api-check`, self-test `tools/test_gen_api.sh` with 6 planted defects).
  Evaluated by a fresh agent with only the index and README (3/3 tasks, `docs/replay/2026-11-08-api-eval.md`).
- `docs/which-theorem.md` (decision tree), `docs/cookbook.md`, `docs/applications.md`, `docs/downstream.md`,
  `docs/design/leading-term.md`, `.github/ISSUE_TEMPLATE/phase-does-not-fit.md`.
- Owner memo on CONTRIBUTING step 5 (`docs/decisions/2026-11-08-step5-memo.md`, refereed); v0.4.0 notes prepared.
- Records: API3 plant re-run and an erratum in the API3 answers (a cited record part did not exist).

### CI and release (session 6; `docs/decisions/2026-11-08-ci-release-review.md`)
- One composite action `setup-lean` (pinned toolchain archive, SHA-256 checked on every run, retries, cached; no
  elan, whose installer fetched an unpinned latest binary and made every push of the session red during a GitHub
  outage). Workflows by purpose: `ci` (quick, tools, consumer; pull requests and `main`), `verify` (the replay as
  parallel jobs after one clean build, a comparator matrix, one `verify / verdict` check; non-draft pull requests to
  `main`, `main`, weekly), `release-candidate` (dispatch; preflight `tools/release_preflight.sh`, full replay on the
  exact commit, assets with `SHA256SUMS` and a Sigstore attestation, the owner's tag and release commands),
  `post-release` (on publishing: tag on `main` with a successful candidate run, attested assets, consumer build
  against the tag, pins pull request), `mathlib-from-source` (dispatch); Dependabot for the pinned actions.
  The owner creates tags and releases; CI never does.

### Licensing and citation (session 6)
- REUSE 3.3 compliant (`reuse lint` in `ci / tools`): licence texts in `LICENSES/` (Apache-2.0, CC-BY-4.0,
  LicenseRef-PublicCertificate for the third-party TSA roots and tokens), comment headers in source files
  (Mathlib-style for Lean), `REUSE.toml` for frozen, generated, record and documentation files. The van der Corput
  files derived from roos-j/lean-oscillatory keep Joris Roos's copyright with a modification notice.
- `CITATION.cff` aligned with ORCID (Thomas Falk III), author email, both licences, the v0.3.0 version DOI, verified
  references (Mathlib, Lean 4, Roos–Praveen, Stein) and MSC2020 codes; `.zenodo.json` refreshed; `codemeta.json`
  added; README "How to cite".

### Statement changes (front-end batch 3, session 5)
Against v0.3.0: **no existing statement changed** (`make commit`: every commitment equals its pinned stamp,
`docs/replay/2026-11-08-session5-API3-verify-all.txt`). Added (front-end batch 3, `OscInt/Statements/Family.lean`, stamp
`stamps/20261108T002603Z-9d03130c8f3a`): S2.2F `StationaryPhaseFamilyStatement`, S3c `FoldCritStatement`, C10
`FamilyCkOfUncurryStatement`, FE-S2.1L `NonStationaryLocalStatement`, FE-S2.2L `StationaryPhaseLocalStatement`, FE-S3L
`FoldLocalStatement`, FE-S4.1′L `D4BoundLocalStatement`, FE-S2.1l `NonStationaryOnStatement`, FE-S2.2l
`StationaryPhaseOnStatement`, FE-S3l `FoldOnStatement`; all ten proved (`proved_by` in `stamps/statements.json`, 37
statements). A release containing them is a minor release (0.4.0).

### Front-end batch 3 (new)
- Uniformity over compact families of phases for nondegenerate stationary phase (S2.2F) and, with the classical
  hypothesis (fold-or-nondegenerate only at critical points), for the fold estimate (S3c, strictly stronger than S3).
- Local smoothness: front ends for S2.1, S2.2, S3 (families indexed by a compact set of a real normed space, smooth
  on `V ×ˢ U`) and S4.1′, and single-phase forms, assuming `ContDiffOn` on an open set containing the amplitude's
  support; the phase may be arbitrary (even discontinuous) outside it.
- C10: `ContDiff` of the uncurried family gives `FamilyCk`.
- Sanity theorems that apply the statement constants to separating data, for all ten statements, with planted
  negative controls (`OscInt/Front/FamilySanity.lean`, `FamilySanity2.lean`,
  `docs/replay/2026-11-08-API3-sanity-plants.txt`).

### Tooling and CI
- `tools/check_release_pin.sh` check 4: the pinned release commit must be contained in HEAD (CI `release-pin` checks
  out full history); check 5: a raw commit pin must be a commit contained in HEAD; the self-test runs the real ancestry
  predicate on a git fixture (adversarial review m1, m2).
- Consumer examples `examples/consumer/ConsumerLocal.lean` (arccos dispersion family, phase singular outside the
  support) and `ConsumerLocalChecks.lean` (non-vacuity and plant falsity), compiled by `make quick`.
- Numerics: pre-registered protocol for the 2D stationary-phase leading term (`docs/prereg/`), program
  `numerics/src/bin/spleading.rs`.
- External downstream dry run of v0.3.0 by tag: `docs/replay/2026-11-08-external-downstream-dry-run-v0.3.0.txt`.

## v0.3.0 — 2026-11-07 (published by the owner; tag `v0.3.0` → 7098f09)

The owner publishes releases; the steps, the SHA-256 pins and (after the release commit) its full hash are in
`docs/release-notes/v0.3.0.md` and `docs/release-notes/v0.3.0.commit`. A first preparation at 2e8707a was withdrawn
after the adversarial review (`review/2026-11-07-API2-adversarial.md`, M1, M6): v0.3.0 is the session's final commit.

### Statement changes
Against v0.2.0 (`stamps/pins.txt` at tag `v0.2.0` and now): **no existing statement changed**. The eleven statement
constants of v0.2.0 keep their statement files byte for byte and their commitments (`make commit`: every commitment
equals its pinned stamp; this session's records under `docs/replay/2026-11-07-*`).
- Added (front-end batch 1): `AmpBoundOfContDiffStatement` (F1), `D4LimitClosedFormStatement` (F2), file
  `OscInt/Statements/FrontEnd.lean`, stamp `stamps/20261107T012459Z-2d5356432156`.
- Added (front-end batch 2): fourteen statements in `OscInt/Statements/Convert.lean`, stamp
  `stamps/20261107T101640Z-4acb308f54f4`: C1 `DdEqIteratedStatement`, C2 `DddEqIteratedStatement`, C3
  `HessDetEqDetStatement`, C4 `CubicCoeffsEqStatement`, C5 `DiscEqCubicDiscrStatement`, C6
  `DiscNeZeroIffIsolatedStatement`, C7 `FoldOrNondegIffStatement`, C7′ `FoldOrNondegOfHasFDerivStatement`, C8
  `GradLowerIffStatement`, C9 `AmpBoundConvStatement`, FE-S2.1 `NonStationaryFEStatement`, FE-S2.2
  `StationaryPhaseFEStatement`, FE-S3 `FoldFEStatement`, FE-S4.1′ `D4BoundFEStatement`.
- `proved_by` set: S4.4 (`OscInt.d4ConstantClosedForm`), F1, F2, and all fourteen batch-2 statements (`OscInt.API.*`).
- New: `stamps/statements.json` itself (v0.2.0 had none); 27 statements.

### Front-end batch 2 (new; statement-first order restored)
- Conversions from Mathlib's idiom to the frozen encodings: `iteratedFDeriv` ↔ `dd`/`ddd` (C1, C2), `hessDet` ↔
  `Matrix.det` of the Hessian matrix (C3), `cubicCoeffs` ↔ the coefficients of D³φ(0)[κ,κ,κ]/6 (C4), `disc` ↔
  Mathlib's `Cubic.discr` (C5), `disc ≠ 0` ↔ isolated critical point (C6), `FoldOrNondeg` ↔ kernel/rank form of the
  Hessian matrix (C7) and from `HasFDerivAt` data (C7′), `GradLower` ↔ Euclidean and max-norm bounds (C8), `AmpBound` ↔
  `ContDiff` + `HasCompactSupport` (C9).
- Front ends for S2.1, S2.2, S3, S4.1′ with `ContDiff`, `tsupport`, `iteratedFDeriv` bounds and linear terms as
  continuous linear functionals (one phase each). Entry point unchanged: `import OscInt.API` (now exposes them).
- Hypothesis helpers `OscInt/Front/Poly.lean` (P2): derivative data of explicit polynomial phases from `ring`
  identities; `examples/consumer/ConsumerFormula.lean`: FE-S3 and FE-S4.1′ on phases given only by a formula.
- Order: statements stamped (RFC 3161 ×3) and reviewed blind (FAITHFUL ×2) before any Lean proof; post-proof
  FAITHFUL ×2; adversarial review answered (`review/2026-11-07-API2-*`). What is and is not evidenced about the order:
  `docs/statements.md`, clarification of 2026-11-07 (lessons 29).

### Machine-checked as stated
- **S4.4** closed forms of the D4 constant (`OscInt.d4ConstantClosedForm`): ∫₀^∞ cos u · u^{−1/3} du = Γ(2/3)/2, and
  c_C = Γ(1/3)²/(√3|Disc C|^{1/6}) for Disc C < 0, c_C = Γ(1/3)²/(Disc C)^{1/6} for Disc C > 0. With S4.2 this is
  the brief's S4 limit with its closed-form constant. Route `docs/proof-S44.md` (real-variable: Fubini and dominated
  convergence for the cosine moment, the chart u = tan θ, GL₂ covariance of the angular integral, reduction to two
  normal forms, Beta integrals, Legendre duplication and Euler reflection); the hand-off's Abel/complex-rate route
  was replaced because `Complex.integral_cpow_mul_exp_neg_mul_Ioi` takes a real rate (lessons 19).
- `OscInt.d4Constant_example`: the closed form on x³ + 2x²y + 3xy² + 5y³ (disc −367).
- Front-end batch 1 (`OscInt/API.lean`, the new entry point): F1 `OscInt.API.ampBoundOfContDiff` (a Cⁿ amplitude with
  compact support satisfies `AmpBound`) and F2 `OscInt.API.d4LimitClosedForm` (the D4 limit with its closed-form
  constant for one C² amplitude, both umbilics); bridges drafted before the statement review, disclosed. Non-vacuity
  and bite: `OscInt/Front/Sanity.lean`.

### Depending on OscInt (new)
- `stamps/statements.json`: every pinned statement with label, summary, proving theorem, statement file and SHA-256,
  commitment, stamp and stamped commit; generated (`make statements`) and checked in CI (`statements-check`).
- `tools/oscint_check.py`: a downstream CI checks the toolchain and Mathlib, the statement file hashes, that each
  statement constant comes from its frozen file, syntactic statement types, axioms, a kernel replay of every OscInt
  module and recomputed commitments; it detects drift, not tampering (README); negative controls, one per check, in
  `tools/test_oscint_check.sh` (the first version, found breakable by the adversarial review, is not released).
- `examples/consumer/`: a tested downstream Lake project; README section "Depending on OscInt".
- `docs/policy.md`: semantic versions from v0.3.0, the stable surface, deprecation, and the Mathlib re-freeze rule.

### Developer experience
- `make quick` (fast loop and pull-request job), `make verify-all ONLY="…"` (partial runs, labelled as such),
  a preflight in `verify-all` for missing system tools and shallow clones (lessons 21); CI split into `quick`,
  `verify` (every push, weekly), `consumer`; `CONTRIBUTING.md`.
- Build noise: `allowNonModules = true` (0 warnings), the Lean step runs once per `verify-all` (`build/lean.ok`),
  `ite_false` for the deprecated `if_false`, the Rust toolchain installed explicitly in CI.
- `tools/check_release_pin.sh` and CI job `release-pin`: CI fails while README, `docs/policy.md` or the consumer
  examples pin a release tag that does not exist, that does not point to the commit recorded in
  `docs/release-notes/<tag>.commit`, or whose notes do not give the SHA-256 of `stamps/statements.json` and
  `tools/oscint_check.py` at that commit (25 self-test cases; hardened after the adversarial review).
- `tools/check_entry_point.sh` (in `make quick`): `import OscInt.API` exposes every statement and proving theorem of
  `stamps/statements.json`.
- `examples/consumer-release/` and CI job `consumer-release`: a downstream project requiring OscInt from GitHub by its
  release tag, built and checked against the pinned SHA-256 (runs once the tag exists).

### Fixed
- Downstream projects that import only `OscInt.API` could not run `tools/oscint_check.py` (it needs every OscInt and
  Blueprint module built): README, the checker's docstring and error message, and CI `consumer-release` now run
  `lake build OscInt Blueprint` first (found by an external dry run, `docs/replay/2026-11-07-external-downstream-dry-run.txt`).
- `lakefile.toml` said version 0.1.0 (then 0.2.0); it, `CITATION.cff` and `.zenodo.json` now say 0.3.0.
- README told users to pin `v0.3.0` before that tag existed; this is now detected (`release-pin`), and README says
  the release is pending.
- `docs/policy.md` showed the pin in `lakefile.lean` syntax next to README's `lakefile.toml`; both use TOML now.
- `docs/ROADMAP.md` and `docs/HANDOFF.md` listed "put `GammaFree.lean` into the next stamp" as open; it already is
  (manifest of `stamps/20261107T012459Z-2d5356432156`, SHA-256 `5dc19eb4…`, the file's current hash).

### Documentation
- `docs/ROADMAP.md`: downstream feedback folded in (explicit constants, local smoothness, asymptotic expansions,
  parametric uniformity, stable dependency with a machine-readable statement list, periodic and lattice settings,
  Keel–Tao).

## v0.2.0 — 2026-11-06

DOI [10.5281/zenodo.24021329](https://doi.org/10.5281/zenodo.24021329) (all versions:
[10.5281/zenodo.24021328](https://doi.org/10.5281/zenodo.24021328)). First release. Machine-checked as stated (`docs/STATUS.md`; record `docs/replay/2026-11-06-S4b-final-verify-all.txt`):

- S1 one-dimensional van der Corput lemma with amplitude, constants 3, 8, 18 (`OscInt.vanDerCorput_one/two/three`;
  proof ported from roos-j/lean-oscillatory, Mathlib PR #39406).
- S2.1 non-stationary phase, O(m^{-N}), uniform over compact families and all linear terms (`OscInt.nonStationary`).
- S2.2 nondegenerate stationary phase, O(m^{-1}), uniform in the linear term (`OscInt.stationaryPhase`).
- S3 uniform fold estimate, O(m^{-5/6}) (`OscInt.fold`).
- S4.1 uniform D4⁺ estimate t^{-2/3}, uniform in the linear term (`OscInt.d4Bound`); S4.1′ the same for both umbilics,
  `disc ≠ 0` (`OscInt.d4BoundNe`).
- S4.2 D4 limit t^{2/3}∫e^{itφ}A → c_C A(0), c_C defined without the Gamma function (`OscInt.d4Limit`).
- S4.3 c_C > 0 by an alternating-series argument, proof Gamma/Beta/Mellin-free by name (`OscInt.d4ConstantPos`).

Not yet proved: S4.4, the closed forms of c_C (statement frozen and reviewed). The brief's limit with the constant
Γ(1/3)²/(√3|Disc|^{1/6}) is S4.2 together with S4.4.

Trust chain: statements stamped (RFC 3161 ×3, OpenTimestamps pending) and blind-reviewed before proofs; axiom audit
(`propext`, `Classical.choice`, `Quot.sound` only); `lake comparator` against the frozen challenges; replay by
`leanchecker` per module and six export kernels (Lean, Lean paranoid, lean4lean, nanoda, con-leche, con-ron), with
nanoda also built from source in CI. Reviews are by AI referees (calibrated: 8/8 planted errors caught); no human
review yet. Toolchain: Lean v4.35.0, Mathlib `56a0058`.
