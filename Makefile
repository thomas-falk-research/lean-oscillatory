# SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>
#
# SPDX-License-Identifier: Apache-2.0

# Every target exits non-zero on failure. A target with nothing to check yet writes build/skipped/<target>;
# verify-all then reports INCOMPLETE, never PASS.
# Keep raw command-line data out of the environment before the first
# $(shell ...) below. GNU Make 4.4 expands exported values for that call.
unexport MODE JOBS
LAKE ?= lake
T := tools/target/release
B := build
SKIP = mkdir -p $(B)/skipped && touch $(B)/skipped/$@
UNSKIP = mkdir -p $(B)/skipped && rm -f $(B)/skipped/$@
LATEST_STAMP = $(lastword $(sort $(wildcard stamps/2*/)))

.PHONY: push-gate anchors api api-check docs-check stamp-preflight challenge-export tools tools-test verify-toolchain lean guard lean-replay commit comparator stamp stamp-verify verify-all numerics sbom \
	quick statements statements-check release-pin entry-point inventory

tools:
	cd tools && cargo build --release --locked --quiet

tools-test:
	cd tools && cargo test --release --locked --quiet

verify-toolchain: tools
	$(T)/toolchain .

guard: tools
	$(T)/guard .

# `lean` runs once per change: `lean-replay`, `commit` and `comparator` depend on the marker `$(B)/lean.ok`, which
# is rebuilt only when a Lean source, the Lake configuration or the toolchain pin is newer (lessons 7).
LEAN_INPUTS := $(shell find OscInt Blueprint Challenge tools/lean -name '*.lean' 2>/dev/null) OscInt.lean Blueprint.lean \
	Challenge.lean Axioms.lean StatementTypes.lean MathlibNames.lean GammaFree.lean lakefile.toml lake-manifest.json \
	lean-toolchain

$(B)/lean.ok: $(LEAN_INPUTS)
	$(MAKE) lean

lean: tools
	rm -f $(B)/lean.ok
	$(LAKE) build
	mkdir -p $(B) && $(LAKE) env lean Axioms.lean > $(B)/axioms.out
	$(T)/audit $(B)/axioms.out . $(B)/audited.txt
	$(LAKE) env lean StatementTypes.lean
	$(LAKE) env lean MathlibNames.lean > /dev/null
	$(LAKE) env lean GammaFree.lean
	touch $(B)/lean.ok

# `make lean-replay JOBS=N` runs up to N (1 to 16) `leanchecker` processes at a time in replay step 1, by setting
# OSCINT_REPLAY_JOBS for this run over any value inherited from the environment; without JOBS the inherited value, and
# without either 1 (sequential). An invalid value stops the replay before it starts (tools/src/bin/replay.rs). Only a
# JOBS on the make command line counts (a JOBS in the environment is a generic name and is ignored); its raw text
# (`$(value JOBS)`, not expanded) reaches the replay as an exported variable, never as shell text, and `JOBS=` is
# passed empty, which the replay rejects (session 20, findings L3 and N2 of the hop-entry/REP-B review).
ifeq ($(origin JOBS),command line)
lean-replay: export OSCINT_REPLAY_JOBS := $(value JOBS)
endif
lean-replay: $(B)/lean.ok tools
	$(T)/replay . $(B)/audited.txt $(B)/replay

commit: $(B)/lean.ok tools
	$(UNSKIP); $(LAKE) build oscint-commit-env && { $(T)/commit $(B)/commit || { [ $$? -eq 3 ] && $(SKIP); }; }

comparator: $(B)/lean.ok tools
	$(UNSKIP); $(T)/challenge check-all . || { [ $$? -eq 3 ] && $(SKIP); }

challenge-export: tools
	$(T)/challenge export-all .

# Refuse a dirty tree before minutes of commitments and exports, not after them (lessons 25).
stamp-preflight:
	@test -z "$$(git status --porcelain)" || { echo "stamp: refusing a dirty tree; park new files outside the tree (lessons 25):"; git status --porcelain; exit 1; }

stamp: stamp-preflight commit challenge-export
	$(T)/stamp create . stamps/$(shell date -u +%Y%m%dT%H%M%SZ)-$(shell git rev-parse --short=12 HEAD)

# Only an absent pins.txt is "nothing pinned yet"; one that exists in any other form (a directory, a symlink, dangling
# or not) goes to `stamp verify-every`, which rejects it (session 19 audit: `[ -f ]` skipped those, giving INCOMPLETE).
stamp-verify: tools
	$(UNSKIP); if [ -e stamps/pins.txt ] || [ -L stamps/pins.txt ]; then $(T)/stamp verify-every .; else echo "stamp-verify: SKIPPED: no pinned stamp yet"; $(SKIP); fi

# The read-only build inventory (tools/src/inventory.rs; owner decision 7 of 2026-12-01): build products whose source
# is gone, before expensive work. `make inventory` checks in mode prebuild (missing outputs allowed), which verify_all
# also runs before its first step; `make inventory MODE=prebuilt` and `MODE=postbuild` also fail on missing outputs.
# It prints exact paths and the commands that would move them away, and changes nothing. Only a MODE on the make
# command line counts, and only one of the three words reaches the shell; anything else (`MODE=` too) is passed as
# `invalid-mode`, which the tool rejects with exit status 2; MODE is not exported, so its text is never expanded
# (tools/test_makefile_failclosed.py).
ifeq ($(origin MODE),command line)
INVENTORY_MODE := $(value MODE)
else
INVENTORY_MODE := prebuild
endif
INVENTORY_ARG := $(if $(filter 1,$(words $(INVENTORY_MODE))),$(or $(filter prebuild prebuilt postbuild,$(INVENTORY_MODE)),invalid-mode),invalid-mode)
inventory: tools
	$(T)/inventory $(INVENTORY_ARG) .

# `make verify-all ONLY="lean guard"` runs only those steps (reported as a partial run, never as a full PASS).
verify-all: tools
	python3 -I tools/replay_preflight.py --self-test && python3 -I tools/replay_preflight.py check .
	$(T)/verify_all $(foreach s,$(ONLY),--only $(s))

# Which checks a push needs, from the paths it changes (docs/lessons.md, rule 18): `make push-gate` prints them,
# `make push-gate RUN=1` runs them.
push-gate:
	python3 -I tools/push_gate.py --self-test > /dev/null && python3 -I tools/push_gate.py $(if $(RUN),--run) .

# Bitcoin anchors of the stamps' OpenTimestamps proofs, out of place under anchors/ots/ (docs/lessons.md, rule 21).
# Needs the network and the pinned environment of tools/requirements-ots.txt: `make anchors OTS_PYTHON=.venv-ots/bin/python`.
OTS_PYTHON ?= python3
anchors:
	$(OTS_PYTHON) -I tools/ots_anchor.py --self-test && $(OTS_PYTHON) -I tools/ots_anchor.py upgrade . && $(OTS_PYTHON) -I tools/ots_anchor.py check .

# The fast local loop and the pull-request CI job: build, guard, axiom audit, statement types, Mathlib names,
# Gamma-free check, statement list, documentation checks. Minutes with a warm cache; `verify-all` adds the kernel
# replay, commitments, comparator and stamps (three to three and a half hours on the 4-core session machine: 3 h 04 min in session 12; a run of session 13 was at comparator configuration 10 of 20 after 2 h 03 min).
quick: guard statements-check api-check docs-check
	$(MAKE) --no-print-directory lean
	$(MAKE) --no-print-directory entry-point

# SPDX bill of materials: every file with its copyright text, licence and checksum (REUSE tool, `pip install reuse`).
# Not committed (it changes with every commit); it is built for a release and attached to it
# (docs/decisions/2026-11-19-attribution-blocks.md).
REUSE ?= reuse
sbom:
	mkdir -p $(B) && $(REUSE) spdx -o $(B)/oscint.spdx && grep -c '^FileName:' $(B)/oscint.spdx

# `import OscInt.API` exposes every statement and proving theorem of stamps/statements.json, and the P1 acceptance
# example (front ends on phases given only by a formula) elaborates against the root build.
entry-point:
	tools/check_entry_point.sh --self-test && tools/check_entry_point.sh
	$(LAKE) env lean -DautoImplicit=false examples/consumer/ConsumerFormula.lean
	$(LAKE) env lean -DautoImplicit=false examples/consumer/ConsumerLocal.lean
	$(LAKE) env lean -DautoImplicit=false examples/consumer/ConsumerLocalChecks.lean
	$(LAKE) env lean -DautoImplicit=false examples/api/Snippets.lean
	$(LAKE) env lean -DautoImplicit=false examples/consumer/ConsumerLattice.lean
	$(LAKE) env lean -DautoImplicit=false examples/consumer/ConsumerGlobalChecks.lean
	$(LAKE) env lean -DautoImplicit=false examples/consumer/ConsumerLatticeExplicit.lean
	$(LAKE) env lean -DautoImplicit=false examples/consumer/ConsumerVector.lean
	$(LAKE) env lean -DautoImplicit=false examples/consumer/ConsumerPhotonLattice.lean
	$(LAKE) env lean -DautoImplicit=false examples/consumer/ConsumerColdPlasma.lean
	$(LAKE) env lean -DautoImplicit=false examples/consumer/ConsumerPhaseMixing.lean
	$(LAKE) env lean -DautoImplicit=false examples/consumer/ConsumerWhistler.lean
	$(LAKE) env lean -DautoImplicit=false examples/consumer/ConsumerLatticeSchrodinger.lean
	$(LAKE) env lean -DautoImplicit=false examples/consumer/ConsumerD4Uniform.lean
	$(LAKE) env lean -DautoImplicit=false examples/consumer/ConsumerPeriodicAnalytic.lean
	$(LAKE) env lean -DautoImplicit=false examples/consumer/ConsumerKusminLandau.lean
	$(LAKE) env lean -DautoImplicit=false examples/consumer/ConsumerFiniteRing.lean
	$(LAKE) env lean -DautoImplicit=false examples/consumer/ConsumerHadamardWalk.lean
	$(LAKE) env lean -DautoImplicit=false examples/consumer/ConsumerSecondDerivSharp.lean
	$(LAKE) env lean -DautoImplicit=false examples/consumer/ConsumerStationaryLeading.lean

# The API index docs/api.json and examples/api/Snippets.lean, generated from stamps/statements.json and
# docs/api/annotations.json (`tools/gen_api.py`); `api-check` fails on drift (and is part of `quick`).
api:
	python3 -I tools/gen_api.py .

api-check:
	tools/test_gen_api.sh && python3 -I tools/gen_api.py --check .

# Documentation consistency: paths, tables, STATUS vs statements.json, release pins, privacy (tools/check_docs.py,
# ROADMAP "Standing: repository hygiene"); each check has a negative control in --self-test. The release pins are
# defined once in tools/release_pins.py; tools/test_release_pins.py runs its rewrite and check on disposable
# repositories (planted defects, the v0.8.0 session-log incident, a full copy of this tree).
docs-check:
	python3 -I tools/check_docs.py --self-test && python3 -I tools/test_release_pins.py && python3 -I tools/check_docs.py .

# stamps/statements.json: the machine-readable list of pinned statements for downstream projects (README).
statements: tools
	$(T)/statements gen .

statements-check: tools
	$(UNSKIP); $(T)/statements check . || { [ $$? -eq 3 ] && $(SKIP); }

numerics:
	cd numerics && cargo build --release --locked --quiet && ./target/release/oscint-numerics

# Opt-in offline experiments, separate from the formal acceptance replay.
# See experiments/README.md for the pinned Python dependencies.
.PHONY: research-check
PYTHON ?= python3
research-check:
	nice -n 19 "$(PYTHON)" -B experiments/replay.py

# The release tag that README pins exists and its release notes give the pinned SHA-256s (tools/check_release_pin.sh).
release-pin:
	tools/check_release_pin.sh --self-test && tools/check_release_pin.sh
