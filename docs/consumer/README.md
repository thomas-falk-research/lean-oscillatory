<!--
SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>

SPDX-License-Identifier: CC-BY-4.0
-->

# Numerical workflows with OscInt (experimental)

For researchers who do not use Lean day to day. The Python and Rust checkers implement the same numerical contract
independently, in exact rational arithmetic; neither checker is formally verified.

State on 2026-12-02:

- **Library.** The Lean library's latest release is v0.8.0 (published 2026-12-02;
  [release notes](../release-notes/v0.8.0.md), which give the SHA-256 of its statement list). The library's release
  and the checkers' version are separate.
- **Checkers.** Both are version 0.5.0, a development version: source in this repository only, not released, not
  tagged, and not published as packages. Nothing is on PyPI or crates.io; install from a checkout
  ([below](#installing-from-source-nothing-is-on-pypi-or-cratesio)).
- **Contract.** [Contract 0.1](../contract/certificate-v0.md) with [its 0.2 amendments](../contract/certificate-v0.2.md)
  is what `make` writes and `check` applies by default. [Contract 0.3](../contract/certificate-v0.3.md) adds an
  opt-in strict certificate format (`make --contract 0.3`): a CERTIFIED verdict then needs a pinned statement list
  and, for every kind that cites a theorem, a pinned acceptance manifest that lists the statement.
- **No acceptance manifest is in force** ([acceptance evidence](../acceptance/README.md)); the only manifests in the
  repository are the SYNTHETIC test fixtures of `docs/contract/fixtures-v0.3/`. So today a format-0.3 certificate of
  a theorem-bearing kind ends UNRESOLVED at best, and only the theorem-free kind `bessel-j` can be CERTIFIED under 0.3.
- **`hop-entry`** is implemented and its statement is proved, but the kind is gated: neither checker answers
  CERTIFIED for it, under either format ([below](#the-kind-hop-entry-implemented-proved-gated)).

See also [proof status](../STATUS.md), the [Python instructions](../../python/README.md) and the
[Rust instructions](../../rust/oscint-cert/README.md).

## First workflow: from a supported input to evidence

Run record, 2026-12-02: every command of this section and of the next was run at commit fe125f0 with the checkers
0.5.0, from the directory `python/` of a checkout, with Python 3.13.18 (CPython, Linux x86_64) and the Rust checker
built by `cargo build --release --locked -j 2` in `rust/oscint-cert/` with rustc 1.97.0 (2d8144b78 2026-07-07) and
cargo 1.97.0, with `EXPECTED_SHA` set to the value in the v0.8.0 release notes (the statement list of fe125f0 has
that SHA-256). The statuses and exit codes were the ones stated. The same steps were also run from an installed
wheel and an installed Rust binary, in a directory outside the checkout
([Installing from source](#installing-from-source-nothing-is-on-pypi-or-cratesio)).

Earlier record, kept as history: Every command below was run on 2026-11-30, at commit 67704f8 with the checkers 0.4.0 and again at 15ce748 with
0.4.1 (the same statuses and exit codes), from the directory `python/` of a checkout, with Python 3.13.18 and the Rust checker built by `cargo build --release --locked` in `rust/oscint-cert/`.

1. Choose a trusted release or an exact reviewed commit, read the contract and the assumptions of the kind you use,
   and obtain the expected SHA-256 of that commit's statement list (`stamps/statements.json`) from trusted metadata,
   independently of the bytes you are about to check (the release notes of a release give it). Keep the raw list.
2. List the kinds and their assumptions, then produce a certificate. Producing is not certifying.

   ```bash
   python3 -m oscint_cert kinds
   python3 -m oscint_cert make lattice-envelope --inputs '{"d": 1, "t": "2"}' --statements ../stamps/statements.json > cert.json
   ```

3. Check it against your independently obtained pin. Set `EXPECTED_SHA` to that value yourself; a digest computed
   from the file in your checkout is a local self-pin, which shows byte identity and nothing about trust.

   ```bash
   python3 -m oscint_cert check cert.json --statements ../stamps/statements.json --expect-statements-sha256 "$EXPECTED_SHA"
   ```

   The verdict is JSON on standard output: `status` (here CERTIFIED, exit code 0), the recomputed exact enclosure,
   the statement it rests on with its commitment and proving theorem, the assumptions, and `certificate_sha256`, the
   SHA-256 of the raw certificate bytes. A wrong pin is a transport error: exit code 3, a message on standard error,
   no verdict.
4. Check the same raw certificate with the independent Rust checker and compare `status`, `certificate_sha256` and
   the statement; each checker computes its own enclosure (`recomputed`) at its own precision, so the end points
   differ, and what must hold is that the two enclosures intersect (corrected 2026-11-30: an earlier version of this
   step said to compare the enclosures, which would report a false disagreement). Compare the statement by its
   `label`, `name`, `commitment` and `proved_by`, and the assumptions by their `key` (corrected 2026-12-02: the two
   verdicts word the descriptive texts differently, namely `statement.rung`, `numeric_rung`, each assumption's
   `text`, and the Rust verdict gives every assumption a `rung` of its own, so comparing the whole `statement` or
   `assumptions` objects reports a false disagreement; `checker` names the implementation):

   ```bash
   ../rust/oscint-cert/target/release/oscint-cert check cert.json --statements ../stamps/statements.json --expect-statements-sha256 "$EXPECTED_SHA"
   ```

5. Keep, for each result: the model and its units, the source revision, the raw certificate and verdict bytes, the
   checker name and version, the expected and the actual digest of the statement list, the status and its reasons.
   Reproduce in a separate environment before you rely on it.

The steps above, with the gated `hop-entry` case and three refusals (a non-Hermitian stencil, a float input, a
wrong pin), are a runnable script in each language (experimental examples, not part of either checker's interface):
`examples/python/entry_workflow.py` (`PYTHONPATH=python python3 examples/python/entry_workflow.py --statements
stamps/statements.json --expect-statements-sha256 "$EXPECTED_SHA" --rust-checker
rust/oscint-cert/target/release/oscint-cert --out <new directory>`, from the repository root) and
`rust/oscint-cert/examples/entry_workflow.rs` (`cargo run --release --locked --example entry_workflow --
--statements ../../stamps/statements.json --expect-statements-sha256 "$EXPECTED_SHA" --out <new directory>`, from
`rust/oscint-cert/`). Each exits 0 only if every step ends as stated; `--local-self-pin` replaces the pin by the
file's own digest and labels every line as a local self-pin. The Python script checks its certificates again with the
Rust checker (status, digest and statement equal, enclosures intersecting); the Rust example's certificates can be
checked by the Python command line from its `--out` directory.

## Installing from source (nothing is on PyPI or crates.io)

Neither checker is published: `pip install oscint-cert` and `cargo install oscint-cert` do not install this
software, and a package of that name on a public index is not this project's. Both routes below start from a
checkout and were run on 2026-12-02 at fe125f0 (Linux x86_64, Python 3.13.18, pip 26.2.2, build 1.6.1,
setuptools 84.2.1, rustc and cargo 1.97.0); `SCRATCH` is a directory outside the checkout. The Python checker needs
nothing but the standard library, so running it from `python/` as in the first workflow needs no installation at all.

Python, from the repository root (the build tools come from the default package index; the checker has no
dependency):

```bash
python3 -m venv "$SCRATCH/venv-build"
"$SCRATCH/venv-build/bin/python" -m pip install build
"$SCRATCH/venv-build/bin/python" -m build --outdir "$SCRATCH/dist" python
python3 -m venv "$SCRATCH/venv-wheel"
"$SCRATCH/venv-wheel/bin/python" -m pip install --no-index "$SCRATCH/dist/oscint_cert-0.5.0-py3-none-any.whl"
"$SCRATCH/venv-wheel/bin/python" -m oscint_cert kinds
"$SCRATCH/venv-wheel/bin/oscint-cert" kinds
```

The build writes a wheel and a source archive (and leaves a git-ignored `oscint_cert.egg-info` directory in
`python/`). Installed from the wheel in an empty environment, `importlib.metadata.version("oscint-cert")` is
`0.5.0`, the module is loaded from the environment and not from the checkout, `py.typed` is installed, and both
`python -m oscint_cert` and the console script `oscint-cert` work from any directory. Installing the source archive
instead (`pip install` of the `.tar.gz`, which builds it in an isolated environment with the pinned setuptools) gave
the same module files, byte for byte.
What the archives do not contain: the licence texts (`LICENSE` and `NOTICE` are at the repository root, outside
`python/`; the metadata says `Apache-2.0`), and a runnable test-suite (the source archive holds the `test_*.py`
files only, without their support modules and fixtures; run the tests from a checkout).

Python versions, observed 2026-12-02 on that machine: 3.13.18 and 3.12.3 run the workflow and the test-suite; under
3.11.18 the package cannot be imported (a `TypeError` from `reprlib.Repr` in `oscint_cert/rational.py`), so every
command ends with a traceback, exit code 1 and nothing on standard output, although the metadata declares 3.11.
That was fixed on the same day, with a regression test (the limits are now set as attributes); after the fix the
package imports and the CI test line passes under 3.11.18 (531 tests). A checkout older than the fix needs 3.12 or
later. Never read an exit code without the verdict it belongs to.

Rust, from `rust/oscint-cert/` (dependencies are pinned in `Cargo.lock` and fetched from crates.io; the crate
itself is `publish = false`):

```bash
cargo build --release --locked -j 2
cargo install --path . --locked --root "$SCRATCH/install" -j 2
"$SCRATCH/install/bin/oscint-cert" --help
```

The installed binary has the commands `check` and `make` (`--help` prints the usage; there is no `kinds` command and
no `--version`: both are usage errors, exit code 3; the library function `oscint_cert::kinds()` lists the kinds).
The Python console script and the Rust binary are both called `oscint-cert`: with both on `PATH` the first one
found runs, so call each by its full path, and identify a verdict's origin by its `checker` field
(`oscint-cert 0.5.0` is Python, `oscint-cert-rs 0.5.0` is Rust). As a library, a separate Cargo project with
`oscint-cert = { path = "<checkout>/rust/oscint-cert" }` built and verified a certificate from bytes with
`oscint_cert::api::{PinnedRegistry, verify_bytes}`.

Time to a first CERTIFIED verdict, each step measured once on 2026-12-02 on a 4-core container under concurrent
load (single measurements, not a benchmark): Python, wheel route: create two environments 5.3 s, install `build`
0.8 s, build 3.5 s, install the wheel 0.5 s, `make` 0.18 s, `check` 0.07 s (without installation, from `python/`:
`make` 0.06 s, `check` 0.07 s); Rust: `cargo build --release --locked -j 2` including the download of the pinned
dependencies 22.5 s, `cargo install` reusing that build 0.3 s, `make` and `check` below 0.01 s each.

## Outcomes observed, by input

Each row was run on 2026-12-02 with the installed Python checker and, separately, with the installed Rust binary
(each on certificates made by its own `make`; the unedited certificates of each producer were then also checked by
the other checker). The two agreed on the status and the exit code in every row and on every certificate; reason
texts differ. "No verdict" means exit code 3, a message on standard error and nothing on
standard output (contract 0.1, section 5, "Exit codes"; contract 0.2, section 5, "Transport error").

| Input | Outcome | Exit code | Where the contract says so |
|---|---|---|---|
| a `lattice-envelope` certificate from `make`, the right pin | CERTIFIED | 0 | 0.1, section 5 |
| the same certificate, a wrong `--expect-statements-sha256` | no verdict | 3 | 0.1, section 5 |
| the same certificate, no pin (format 0.2) | CERTIFIED, with `statements_pinned` false in the verdict | 0 | 0.1, section 5; 0.3, section 6 |
| `make` with a JSON number for an exact input (`"t": 2.5`) | no certificate | 3 | 0.1, section 5 |
| a certificate edited to hold a number where a numeral string is required | REJECTED | 1 | 0.1, section 5, rule 1 |
| `null` as the certificate | REJECTED | 1 | 0.1, section 5 |
| `make hop-entry` with a non-Hermitian stencil | no certificate | 3 | 0.2, section 8 |
| a `hop-entry` certificate edited to a non-Hermitian stencil | REJECTED | 1 | 0.2, section 8 |
| a correct `hop-entry` certificate, format 0.2, the right pin | UNRESOLVED (the gate) | 2 | 0.2, section 8 |
| a format-0.3 certificate (`make --contract 0.3`), list not pinned | UNRESOLVED (rule 6) | 2 | 0.3, section 5 |
| a format-0.3 `lattice-envelope` or `hop-entry` certificate, the right pin, no manifest | UNRESOLVED (rule 7) | 2 | 0.3, section 5 |
| a format-0.3 `bessel-j` certificate, the right pin, no manifest | CERTIFIED | 0 | 0.3, section 5 |
| the fixture `hop-entry` certificate with the SYNTHETIC fixture manifest, both pinned (matrix row N18) | UNRESOLVED (rule 8, the activation gate) | 2 | 0.3, sections 5 and 8 |
| `--require-format 0.3` with a format-0.2 certificate | no verdict | 3 | 0.3, section 2, step 9 |
| `--acceptance` without `--expect-acceptance-sha256` | no verdict | 3 | 0.3, section 2, step 2 |
| an unknown option; a certificate file that does not exist | no verdict | 3 | 0.1, section 5; 0.3, section 7 |

No input of this run reached CERTIFIED for `hop-entry`. With the SYNTHETIC fixture list and manifest (matrix row
N03) the fixture `lattice-envelope` certificate of format 0.3 is CERTIFIED by both checkers, as the matrix expects;
that shows the mechanism and is not an acceptance. An exit code alone is not a verdict: exit code 1 is also what the
Python interpreter returns for an uncaught error (the Python 3.11 case above, before its fix), so read the status from the verdict
on standard output and treat an empty standard output as "no verdict".

In Python code use `PinnedRegistry`, `make_certificate` and `verify_bytes` (the [Python instructions](../../python/README.md)
document them). Compare `res.status` explicitly; never write `if res`. Write rational numbers as strings such as
`"1/2"`: floats are refused as exact inputs. The Rust library interface is documented in its README.

## The kind `hop-entry`: implemented, proved, gated

`hop-entry` encloses the amplitude `u(t, x)` of `u′ = iHu`, `u(0) = δ_y`, on the infinite lattice ℤ^d for a Hermitian
finite-range hopping with rational coefficients. Its statement HOP-E is proved in Lean and machine-checked as stated,
but the kind stays gated until the owner decides the acceptance design
([`docs/design/2026-11-29-acceptance-provenance.md`](../design/2026-11-29-acceptance-provenance.md)) and a later
contract revision lifts the gate. Until then both checkers answer UNRESOLVED (exit code 2) where a positive check
would otherwise pass (under format 0.3 it also ends UNRESOLVED: by rule 7 without a manifest, and by the
activation gate of rule 8 with one):

```bash
python3 -m oscint_cert make hop-entry --statements ../stamps/statements.json --inputs '{"d": 1, "hops": [{"z": [1], "re": "1/2", "im": "0"}, {"z": [-1], "re": "1/2", "im": "0"}], "t": "1/2", "degree": 12, "source": [0], "target": [1], "domain": {"type": "infinite"}, "digits": 20}' > hop.json
python3 -m oscint_cert check hop.json --statements ../stamps/statements.json --expect-statements-sha256 "$EXPECTED_SHA"
```

A non-Hermitian stencil (for example `"im": "1/3"` at both `z = [1]` and `z = [-1]`) is refused by the producer
(exit code 3). Sign convention: the equation is `u′ = iHu`, so a physical Hamiltonian `iψ′ = H_phys ψ` enters as
`h = −h_phys`. The kind covers neither a finite device (open or periodic box), nor matrix-valued orbitals, nor an
arbitrary initial state. Do not try to bypass the gate by editing a statement list: the pin then fails.

## Reading the results

- **CERTIFIED:** the contract's check succeeded for this certificate, conditional on the pinned statement list and the
  stated assumptions. It is not a human peer review and not a validation of a physical model.
- **REJECTED** (exit code 1): a structural, hypothesis or enclosure check failed; the reasons say which.
- **UNRESOLVED** (exit code 2): an unsupported range or budget, a computation that could not decide, or a gate. Keep
  this outcome in sweeps and plots; it is not a negative answer.
- **Transport error** (exit code 3): no verdict. The byte limits bound how much is read, not how long a read waits: a
  pipe whose writer stalls, or a FIFO with no writer, blocks the checker. For untrusted input use finite regular files
  or bytes in memory, and run the checker under a deadline imposed from outside (for example `timeout`, or a
  supervised worker process with memory and CPU limits). In Python, `oscint_cert.worker.check_in_worker` does this
  on POSIX: `check` in a child process with a wall-clock deadline, an address-space limit and a CPU limit, and an
  outcome whose kind is `verdict`, `transport`, `timeout`, `memory` or `crash`; only `verdict` carries a status, and
  the other four mean that the certificate was not examined.

For applications start with the [researcher quickstart](../researcher-quickstart.md) and
[which theorem](../which-theorem.md). Report a discrepancy through [support](../../SUPPORT.md) or, for a possible false
CERTIFIED, [security](../../SECURITY.md). Finite-domain, region and accelerated propagation kinds described in
research packets are proposals until they are proved, accepted and released; an acceptance manifest has a format
(contract 0.3) but none is in force.
