<!--
SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>

SPDX-License-Identifier: CC-BY-4.0
-->

# Acceptance evidence (producer side; design not yet decided by the owner)

Status, 2026-11-30: **no acceptance manifest is committed, and none is in force.** The design
`docs/design/2026-11-29-acceptance-provenance.md` (option B, a separate manifest) awaits the owner's decision, and
so does certificate contract 0.3, which would let a checker read a pinned manifest. Until both are decided, the kind
`hop-entry` stays gated in both checkers, and nothing here changes a checker, the statement list or a trust rule.

What exists:
- `tools/acceptance.py`, a producer-side verifier and generator for manifests of format `oscint-acceptance/1`. It
  checks joins and hashes from git objects only (never the work tree): the statement list's bytes at the subject
  and the candidate; each entry's tuple at the subject and at its replay commit; that no replay input changed
  between the replay commit and the subject (an explicit allowlist of paths that the replay does not read); the
  replay record's raw SHA-256, its embedded log digest by exact byte offsets, the nine stage lines, the entry's
  `TYPE-OK`, commitment and comparator lines; each review file against the manifest of its stamp, and the stamp's
  RFC 3161 tokens through the repository's `stamp` tool (without it the check fails). Its docstring states every
  check, its basis, and what it does not do: it runs no Lean, a log's hash is integrity and not authenticity, it
  does not judge review dispositions, and an acceptance holds for the manifest's subject, not for a later build.
  `python3 -I tools/acceptance.py --self-test` runs 124 controls on synthetic repositories (each negative control
  must be rejected for its intended reason); `python3 -I tools/test_acceptance.py` adds 22 unit tests.
- `docs/acceptance/candidate-PRP-mapping.tsv`, the evidence mapping for the five statements of batch PRP (PROP-P,
  PROP-S, PROP-U, PROP-R, HOP-E) at the subject `ffb623e648a4a4d6a12ac457e450bbebee1686ff` (the merge of pull
  request 28): replay commit c9a7bda, record `docs/replay/2026-11-29-session18-PRP-verify-all.txt`, the pre-proof
  answers with their stamp `stamps/20261129T131153Z-865ea680ab04` and the post-proof answers with theirs
  `stamps/20261129T142232Z-97eaf991f6a7`. The route-referee answers are not mapped (a choice for the owner).

Result on the real evidence (session 20, 2026-11-30; `docs/progress/2026-11-30-session20-log.md`):

```bash
python3 -I tools/acceptance.py generate --repo . --subject ffb623e648a4a4d6a12ac457e450bbebee1686ff --mapping docs/acceptance/candidate-PRP-mapping.tsv --output /tmp/acceptance-PRP.json
python3 -I tools/acceptance.py check --repo . --candidate HEAD --manifest-file /tmp/acceptance-PRP.json --stamp-tool tools/target/release/stamp
```

The generated candidate manifest has SHA-256 `968bba21e9909b987c9d06fd9d4c33bc41d2b0cbf4a2014a6c77fe882596b426` and
is byte-identical on regeneration; `check` ends `ACCEPTANCE-CHECK PASS (5 entries)`, with the note that the
acceptance is of the subject and that later commits change replay inputs (batch SPLX). Without `--stamp-tool` the same
check fails ("stamp tokens not verified"), as designed. These are self-computed values of a local run: a consumer
must obtain any expected digest from a trusted release, never from this page.

Owner decisions this waits for: the design (option B, and the manifest's path here under `docs/acceptance/` rather
than beside the statement list, where the stamp scanner would read it as a stray stamp directory); whether a partial
manifest (batch PRP first) may be committed before all 115 or more statements are backfilled; which review records
an acceptance requires (pre-proof and post-proof answers, and the route-referee answers?); and contract 0.3 (strict
mode: theorem-bearing kinds of 0.3 need `accepted = true`; the 0.2 gate kept unchanged).
