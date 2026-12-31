<!--
SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>

SPDX-License-Identifier: CC-BY-4.0
-->

# SPARSE and SPARSE-READ. Post-proof answers, 2026-12-31

The subject is `64cccb7c800a6935561e9233038d9b4f9f340696`. All four results passed the
two blind post-proof reviews and a separate adversarial review. The independent replay
audit upheld the registered local run. No reviewer found a blocker or a major problem.
The following are the lead's findings and dispositions, with the limits of each check.

## Provenance

Each referee started in a fresh context in a separate detached, clean clone of the
subject. The lead observed the clean checkouts at the end. No other agent was active
during the acceptance replay. The launch and completion columns bracket the work,
including scheduling and observation delay. The middle columns are the referees'
own UTC readings on December 31. All four reported CPython 3.12.14. None ran Lean.

| Role | Launch record | Start | Finish | Elapsed seconds | Completion observed |
|---|---|---|---|---:|---|
| A, fidelity | 21:55:26 | 21:55:39 | 21:57:16 | 97 | 21:57:37 |
| B, mathematical soundness | 21:55:26 | 21:55:47 | 21:57:38 | 111 | 21:58:06 |
| C, adversarial | 21:55:26 | 21:55:55 | 21:59:11 | 196 | 21:59:33 |
| D, replay audit | 21:57:38 | 21:57:51 | 22:02:19 | 268 | 22:02:39 |

The proof reviews used source inspection and independent arithmetic. The audit
used the raw run, registration, stored products, git objects and the calibration.
The evidence directory below means
`docs/replay/prereg/2026-12-31-session24-SPARSE-results/`.

## Mathematical conclusions

* TAIL. A and B recovered the split into prefix lengths N+1 and N in
  `OscInt/Front/SparseSeriesExterior.lean`. Both omitted tails begin at absolute
  order N+1. Summability is established before subtraction. S2 propagates the
  previous error with factor 1+3/g, allowing perturbed factors larger than one.
  A checked 540 finite rational inputs. Dropping a tail failed on 180 and dropping
  a factor failed on 156. B checked 1,152 cases including 77 positive equalities.
  These are tests of estimates under assumptions, without an inference that the
  numerical producer meets those assumptions.
* READ and BOX. The proof of S3 clips each lower magnitude before squaring and
  counts both components at equal magnitudes. S4 retains signed half ticks. A
  checked 34,236 cases and B checked 14,592 compatible boxes, including odd
  tick widths. The assembly projects all three inclusions from READ to BOX.
* ENTRY. HOP-E supplies the disk bound, both component bounds and uniqueness
  for the strong lattice evolution. A verified the worked degree-two centre
  (15017/30000000, 5001/5000000) and radius 1331/93750000000. Reversing time
  missed both component intervals. A also tested 72 chain variants and four
  higher-dimensional inputs. B checked 15 signed-time instances against a
  multinomial expansion and four empty stencils. C obtained witnesses on 306
  of 312 inputs, with six pure rotations unresolved. C also confirmed that a
  changed plan can leave the candidate unchanged while breaking plan replay.
  The kernel theorem is about the literal Hamiltonian, sites, time and ticks.

## Findings and actions

1. **Minor, B.** The informal endpoint description of `SparseCover` in
   `OscInt/Statements/SparseSeries.lean` can suggest feasibility. At p=1, C=2
   and r=0, take R=P=(100000,100000) and I=(0,0). The two clipped component
   limits for the real axis are 2 and 1. The probability limits are 4 and 1.
   Both pairs are reversed. The one-sided inequalities pass, yet the disk
   contains no compatible point. The additional Lean check
   `Compatibility.lean.txt` proves both facts. The frozen claims already
   require a compatible amplitude or obtain it from HOP-E. Clarified the
   distinction in the specification and lab guide. No frozen file changed.
2. **Informational, A.** The generator enforces a stricter coordinate range
   than `SparseFits`. For C=1 and r=0 at p=1, the upper real tick 100001 can
   satisfy the formal test. The CLI caps it at 100000. The third example in
   `Compatibility.lean.txt` verifies the distinction. Documented the cap.
3. **Minor, C.** A fixed physical sign, hard-coded site, wrong numerator or
   wrong mass could survive the original five generator tests. Extended
   `experiments/ring-lab/test_lean_witness.py` with a mixed-sign 3D offset in
   the repository convention, distinct sites, a degree-12 witness at p=7, an
   unresolved p=8 and a simultaneous convention change in request and record.
   The latter keeps the old endpoints. Both the positive template and all five
   changed copies were run. The unchanged copy passed and the others failed
   assertions. See `witness_mutations.py`, `witness_mutations.out` and
   `Offset.lean.txt`. The lead checked the 3D candidate with Lean and verified
   the numerator and enclosures independently by grouping commuting shifts.
4. **Minor, C.** Some live version and downstream descriptions still counted
   137 entries. Updated them to identify all 141, the source revision and the
   release boundary. Historical counts, release pins and previous records stay
   as published.
5. **Supplementary control, C.** A two-factor test alone need not expose a
   constant exponent of two. The additional Lean record `ThreeFactors.lean.txt`
   verifies the hypotheses at N=x=0 with one contributing row and m=3, g=300.
   Replacing three unit factors by 101/100 gives error 30301/1000000, greater
   than 201/10000. This is post-proof evidence. It does not change the earlier
   sanity record.
6. **Minor, D.** The only textual change in the plant comparison is row A13.
   The faulty count is one less than the observed total. It was 65 in the
   calibration and is 68 here. The detecting obligation and verdict agree.
   Two intentionally malformed inputs still crash one checker in both
   campaigns. The other checks detect those inputs independently.

## Replay scrutiny

D verified all 207 subject tokens and the three registration tokens, checked
69 historical manifests against their commits and examined all 6,079 tracked
entries of the subject. D reproduced the expectations, registration check, four
checks, targets and timestamp controls. D compared the complete planted output
with calibration. The lead ran the plant campaign. Both watchers recorded 652
samples with zero foreign processes. D found agreement within 0.057 seconds
between 381 reported replay durations and the times in the timestamped log.

The export contains 76,489 top-level declaration records, plus 1,253 constructors
and 1,146 recursors. This accounts for the 78,888 count reported by nanoda and
the exporter. Both con checkers report 76,489. The grouped lean4lean count is
three lower. The difference occurs throughout the reference too. The precise
internal reason is unverified. The old 37 comparator counts are unchanged.
The two newer comparisons have lean4lean and con counts 39,224 and 39,227
for SPARSE, and 13,817 and 13,820 for SREAD. The exact comparator total cannot
be inferred from the full-library export alone, since the support lists differ.

Both standalone Lean binaries print the same default-kernel label. The command
lines, distinct binary hashes, process samples during the paranoid step and
the explicit paranoid acceptance in the grouped run distinguish them.
The nanoda printing diagnostic is reproduced on a tiny export. With propext
deliberately removed from the allowed set, the probe exits 1 as required.
Neither the diagnostic nor the six pre-existing linter warnings in Implicit4
indicate a typechecking failure. See `nanoda-controls.txt` and the raw logs.

The audit is local. All reviews were automated and independent in context,
without independent hardware or human expert review. Sampling can miss brief
foreign processes. The draft hosted workflow skipped full verification.
Program correctness, physical calibration and a production certificate format
are outside this evidence.
