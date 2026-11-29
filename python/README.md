<!--
SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>

SPDX-License-Identifier: CC-BY-4.0
-->
# oscint_cert (experimental, version 0.3.0; not published)

OscInt is a Lean 4 library of machine-checked estimates for oscillatory integrals; a *statement* is one of its frozen,
proved propositions. This package evaluates a few of those statements at given numbers and writes the result as a
*certificate*; its `check` command is the one program that may call a certificate CERTIFIED. The contract, with every
definition, is `docs/contract/certificate-v0.md` (version 0.1, revision 3) with the amendments of
`docs/contract/certificate-v0.2.md` (version 0.2, revision 1), which version 0.3.0 implements. Standard library only;
Python 3.11 or later.

```bash
cd python
python3 -m oscint_cert kinds
python3 -m oscint_cert make lattice-envelope --inputs '{"d": 1, "t": "2"}' --statements ../stamps/statements.json > cert.json
python3 -m oscint_cert check cert.json --statements ../stamps/statements.json \
  --expect-statements-sha256 "$(sha256sum ../stamps/statements.json | cut -d' ' -f1)"
python3 -m unittest -v tests.test_cert tests.test_api tests.test_contract_v02 tests.test_review_round2
# (the Arb tests in tests.test_cert need python-flint)
```

A verdict is only as good as the statement list given to `check`. The line above pins the list to the copy in this
checkout; someone who received a certificate and a verdict from elsewhere pins it to the hash in the release notes of
the release they trust. The verdict records the hash (`statements_sha256`), whether it was pinned
(`statements_pinned`) and the hash of the certificate it is about (`certificate_sha256`).

Numbers go in as strings holding exact rationals (`"7/2"`, `"0.25"`) and come out as enclosures `{"lo", "hi"}` whose
ends are fractions such as `"16849268938195967658308169841/500000000000000000000000000000"`; convert them with exact
rational arithmetic (Python: `fractions.Fraction(text)`). `--digits` (10 to 200, default 30) sets the working
precision of `make` and `check`; use the same value for both.

## Contract 0.2 (new in 0.3.0)

- **Formats.** `check` accepts certificates of format `oscint-certificate/0.1` and `oscint-certificate/0.2` (for the
  four kinds the two have the same schema and the same verdicts); `make` writes `oscint-certificate/0.2`; verdicts
  have format `oscint-verdict/0.2`, with the same keys as before.
- **Limits.** A certificate may have at most 1 MiB (1048576 bytes), a statement list at most 8 MiB (8388608 bytes).
  The checker reads at most one byte more than the limit from a file, a pipe, a device or standard input and then
  stops, so a source that never ends cannot hang it or exhaust its memory. More is a *transport error*: exit code 3,
  a message on standard error, nothing on standard output (no verdict, no hash), for `check` and `make` alike. A
  file that cannot be read is a transport error too. Nesting deeper than 32 (the top-level value has depth 1) is
  refused on the text, before the JSON parser builds anything: a REJECTED verdict for a certificate, exit code 3 for
  a statement list. A verdict holds at most 64 reasons (beyond that, the first 63 and one that counts the rest) of at
  most 512 characters each (a longer one is cut to 511 and `…`).
- **Strings.** Every string and key, also `producer`, must be a sequence of Unicode scalar values: a lone surrogate
  escape such as `"\ud800"` (or a reversed pair) makes a certificate REJECTED and a statement list unusable (exit
  code 3). A proper pair such as `"\ud83d\ude00"` is fine.
- **Two numerals.** `a ≤ b` and `lo ≤ hi` are decided exactly when both numerals have at most 4000 characters;
  otherwise from the text (signs, then the digits of integers and decimals); when a fraction is involved and the
  signs are equal and nonzero, the condition is undecided and the length limit gives UNRESOLVED.
- **Unknown kind, or not a JSON value.** An unknown kind is REJECTED, and the verdict's `kind` is `null` (it was the
  string before); so is a text that is not a JSON value under contract 0.2 (invalid UTF-8, a lone surrogate
  anywhere, depth over 32, a duplicate key, a grammar error), whatever kind it names.
- **A computation the checker cannot complete** after the certificate passed rule 1 (a limit of the checker, an
  exhausted budget) is UNRESOLVED with a reason that says so; an internal failure of the checker anywhere else
  after parsing (a defect of the checker) is UNRESOLVED with a reason that names an internal failure. Neither is
  ever REJECTED or CERTIFIED.
- **Statement lists** are unusable (exit code 3) unless `statements` is an array of objects and every number in the
  list is an integer of at most 300 digits written without a fraction or an exponent.
- **The hypothesis of `vdc-hypothesis`.** When the bisection runs out of budget, the checker also evaluates the
  derivative at the end points and on a grid, and narrows a certified sign change to a point where the hypothesis is
  certified to fail; it can only turn UNRESOLVED into REJECTED with an exhibited point, never touch a PASS.

## From Python (experimental, 0.3.0)

`oscint_cert.api` (also exported from `oscint_cert`) is a typed veneer over the same checking function as `check`:
a `CheckResult` holds exactly the verdict the command line prints for the same bytes, list, pin and precision.

```python
import oscint_cert as oc
reg = oc.PinnedRegistry.from_file("../stamps/statements.json", expected_sha256="<hex from the release notes>")
raw = oc.make_certificate("lattice-envelope", {"d": 1, "t": "2"}, reg)   # an untrusted producer
res = oc.verify_bytes(raw, reg)
res.status, res.exit_code, res.statements_pinned   # ("CERTIFIED", 0, True); res.verdict is the full verdict
```

`if res:` raises TypeError on purpose: compare `res.status`. A statement list that is unusable or has the wrong
hash raises `RegistryError` (the command line's exit code 3); a certificate with bad content is a REJECTED result,
not an exception. `make_certificate` refuses Python floats (`FloatInputError`). Installed as a package, the command
line is also available as `oscint-cert`, with the same arguments and exit codes as `python3 -m oscint_cert`.

A transport error is an exception of its own type, `TransportError`, never a verdict: `verify_bytes` measures the
bytes (also a `bytearray` or `memoryview`) before anything is parsed or hashed and raises it above 1 MiB;
`verify_file` reads at most 1 MiB + 1 bytes and raises it for a longer or unreadable file (in 0.2.2 an unreadable
file raised `UsageError`). For a statement list it is a `RegistryTransportError`, which is both a `TransportError`
and a `RegistryError`. All of these are `OscIntError`s, the command line's exit code 3.

**What a `PinnedRegistry` guarantees, and what it does not.** A registry is made only by `PinnedRegistry.from_bytes`
or `.from_file`, which validate and hash the bytes they are given. It holds nothing but those bytes and the expected
hash; its entries and `sha256` are derived from the bytes it holds, which are hashed again, and checked against the
expected hash, every time it is used. Calling the class (`PinnedRegistry(sha256=..., _statements=...)`, the way
finding E-6 of the earlier review obtained a pinned CERTIFIED over an altered list in 0.2.2) raises TypeError, and so
do `dataclasses.replace`, `copy.replace` and subclassing; assigning or deleting an attribute raises
`dataclasses.FrozenInstanceError`; `copy.copy` and `copy.deepcopy` return the same immutable object; entries are
read-only at every depth. Unpickling re-parses and re-hashes the pickled bytes (`from_bytes` on the pickled bytes and
the pickled expected hash), and a pickle is data you must trust like any other input: a pickle edited in the bytes
only gives a `RegistryError` if it was pinned, or an unpinned registry with the hash of the edited bytes, but a pickle
edited in both the bytes and the stored expected hash gives a pinned registry over the edited bytes (just as
`from_bytes` would with those two values; unpickling untrusted data is unsafe in Python anyway).

That is a guard against accidental and ordinary misuse, not a security boundary. Python has no access control, and
code running in the same process is outside the boundary: `object.__setattr__(reg, "_expected", reg.sha256)` pins an
unpinned registry, replacing `_raw` changes the list (the hash reported is then that of the new bytes), and such code
can equally rebind the module's functions, edit its private cache of parsed lists or replace the checker altogether
(a test shows one such edit succeeding). A verdict is worth what the process that computed it is worth; for a verdict
others rely on, run the command line in a process you control, with `--expect-statements-sha256`.

`CheckResult` is guarded the same way (finding M-2): it is made only by `verify_bytes` / `verify_file`, holds only the
verdict's text and parses every field from it, and cannot be constructed, replaced, subclassed or pickled. The
lower-level `oscint_cert.cert.check_bytes(raw, statement_list, *, digits=30, expected_sha256=None)` returns the
verdict as a dict; it takes the statement list's bytes (or a `PinnedRegistry`) and hashes them itself (finding M-1:
in the first 0.3.0 draft it took a mapping, a hash and a pin flag from the caller, which let ordinary code obtain a
pinned CERTIFIED with the genuine hash over a made-up list). No public function takes a statement mapping together
with a hash or a pin flag; the functions that do are internal (`_check`, `_check_bytes`).

## A worked example: your own phase

Is `|ω″| ≥ 4/5` on `[−1/2, 1/2]` for `ω(k) = cos k`, and what does the machine-checked second-derivative bound give
for `|∫_{−1/2}^{1/2} e^{i(100·ω(k) + ξk)} dk|`, every real ξ?

```bash
python3 -m oscint_cert make vdc-hypothesis --statements ../stamps/statements.json \
  --inputs '{"phase": [{"amp": "1", "freq": 1, "fn": "cos"}], "order": 2, "a": "-1/2", "b": "1/2", "mu": "4/5", "t": "100"}' > cert.json
python3 -m oscint_cert check cert.json --statements ../stamps/statements.json
```

`check` answers CERTIFIED (exit code 0) with `"hypothesis": {"status": "PASS", …}` and a `recomputed` enclosure of
`8·80^{−1/2} = 0.8944…`. That is below the trivial bound `b − a = 1`, so here the statement says something.

With `"mu": "9/10"` the hypothesis is false (`|ω″(k)| = cos k` is 0.8776 at the ends). `make` then writes no
certificate: it exits with code 3 and names a point on standard error (`"point": "15/32"`). To see the checker refuse
a false certificate, change `"4/5"` to `"9/10"` by hand in `cert.json` and run `check` again: REJECTED, exit code 1,
with the same point under `hypothesis`.

## What the kinds mean

| Kind | Quantity | Read it as |
|---|---|---|
| `bessel-j` | `J_n(x)` | a certified Bessel value; no statement involved |
| `lattice-population` | `J_n(2t)²` | the probability at site n at time t, one excitation started at site 0 of an infinite chain, time in units of ħ/(hopping amplitude) |
| `lattice-envelope` | `min{1, (C*/2π)^d (2\|t\|)^{−d/3}}` | a bound for the **amplitude** at every site of ℤ^d for a datum of ℓ¹ norm 1; the probability is bounded by its square |
| `vdc-hypothesis` | `(5·2^{k−1} − 2)(t·mu)^{−1/k}` | a bound for `\|∫_a^b e^{i(tω(k) + ξk)} dk\|` once `\|ω^{(k)}\| ≥ mu` on [a, b] has been certified |

Exit codes: `check` 0 CERTIFIED, 1 REJECTED, 2 UNRESOLVED, each with a verdict on standard output; 3 for anything
that is not a verdict (command line, a transport error: an unreadable file, a certificate of more than 1 MiB or a
statement list of more than 8 MiB; an unusable or unexpected statement list), with a message on standard error and
nothing on standard output. `make`: 0 with a certificate, otherwise 3 with a message (also for a statement list of
more than 8 MiB). UNRESOLVED means the checker could not decide within its limits (contract,
section 4); it is never a rounded answer. The slowest inputs the limits allow (a Bessel argument near 400 written with
100 digits) took 32 s to 76 s in the lead's test; ordinary inputs take well under a second.
