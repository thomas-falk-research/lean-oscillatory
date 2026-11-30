<!--
SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>

SPDX-License-Identifier: CC-BY-4.0
-->

# Numerical workflows with OscInt (experimental)

For researchers who do not use Lean day to day. The Python and Rust checkers implement the same numerical contract
independently, in exact rational arithmetic; neither checker is formally verified. Both are version 0.4.1, available
as source in this repository and not published as packages. The Lean library's release (v0.7.0) and the checkers'
version are separate. See [proof status](../STATUS.md), the [Python instructions](../../python/README.md), the
[Rust instructions](../../rust/oscint-cert/README.md), and [contract 0.1](../contract/certificate-v0.md) with
[its 0.2 amendments](../contract/certificate-v0.2.md).

## First workflow: from a supported input to evidence

Every command below was run on 2026-11-30, at commit 67704f8 with the checkers 0.4.0 and again at 15ce748 with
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
   step said to compare the enclosures, which would report a false disagreement):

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

In Python code use `PinnedRegistry`, `make_certificate` and `verify_bytes` (the [Python instructions](../../python/README.md)
document them). Compare `res.status` explicitly; never write `if res`. Write rational numbers as strings such as
`"1/2"`: floats are refused as exact inputs. The Rust library interface is documented in its README.

## The kind `hop-entry`: implemented, proved, gated

`hop-entry` encloses the amplitude `u(t, x)` of `u′ = iHu`, `u(0) = δ_y`, on the infinite lattice ℤ^d for a Hermitian
finite-range hopping with rational coefficients. Its statement HOP-E is proved in Lean and machine-checked as stated,
but the kind stays gated until the owner decides the acceptance design
([`docs/design/2026-11-29-acceptance-provenance.md`](../design/2026-11-29-acceptance-provenance.md)) and a later
contract revision lifts the gate. Until then both checkers answer UNRESOLVED (exit code 2) where a positive check
would otherwise pass:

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
CERTIFIED, [security](../../SECURITY.md). The acceptance manifest, finite-domain, region and accelerated propagation
kinds described in research packets are proposals until they are proved, accepted and released.
