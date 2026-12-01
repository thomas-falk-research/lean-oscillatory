# SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>
#
# SPDX-License-Identifier: Apache-2.0
"""Run `check` in a separate worker process with a deadline and a memory limit (POSIX).

The checker's transport limits bound bytes, not time (contract 0.2, section 5, "Time"): a stalled pipe or a FIFO
with no writer blocks it indefinitely, and nothing inside the checker can prevent that. This module is the caller's
side of that boundary, outside the checker: it starts `python -I` on a short bootstrap in a child process of its own
session (process group), with standard input closed. The bootstrap sets the child's own address-space limit
(RLIMIT_AS) and CPU-time limit (RLIMIT_CPU) with `resource.setrlimit` and then runs this package's command line; no
code runs between fork and exec in the parent's image (no `preexec_fn`, which is unsafe in a multi-threaded parent).
The parent reads the child's standard output and standard error while it runs, each with a bound (standard output:
at most `STDOUT_CAP` bytes, else the child is killed; standard error: only its last `STDERR_KEEP` bytes are kept),
kills the child's process group at the wall-clock deadline, and reports what happened as a `WorkerOutcome`.

A worker failure is never a verdict. `outcome.kind` is one of:
  "verdict"    the checker printed a verdict and its exit code is the one of the verdict's status (0 CERTIFIED,
               1 REJECTED, 2 UNRESOLVED); `outcome.verdict` is the parsed verdict object and `outcome.stdout` the
               raw bytes printed;
  "transport"  exit 3: a command-line, transport or registry error; no verdict (the checker's own message is in
               `outcome.stderr`); an exit 3 whose standard error names a MemoryError is "memory" instead;
  "timeout"    the wall-clock deadline passed (the worker was killed) or the CPU-time limit was reached; no verdict;
  "memory"     the worker ran out of memory: a MemoryError that the checker did not turn into a verdict (also while
               the interpreter imports the checker under the limit, and also one that the checker reported as a
               transport error, exit 3, e.g. "the verdict format could not be chosen (internal failure of the
               checker: MemoryError ...)" under contract 0.3 pins), or the worker was killed by the kernel; no
               verdict;
  "crash"      any other end (a signal, an unexpected exit code, output that is not a verdict, a verdict whose exit
               code is not its status's, standard output longer than `STDOUT_CAP`, limits that could not be set);
               no verdict.
A MemoryError that the checker itself catches is part of its verdict (UNRESOLVED, "internal failure of the
checker"): the kind is then "verdict", and a caller that set the limit decides what such a verdict means
(`oscint_cert.workflow` reports it as a worker limit). Only "verdict" carries a status. A consumer must treat every
other kind as "the certificate was not examined", never as REJECTED or UNRESOLVED.
"""
import json
import os
import selectors
import signal
import subprocess
import sys
import time
from dataclasses import dataclass

_PACKAGE_PARENT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
STDOUT_CAP = 16 << 20                   # a verdict is bounded (contract 0.2, section 5); this cap is only a backstop
STDERR_KEEP = 64 << 10                  # the last bytes of standard error kept while the child runs
BOOT_LIMITS_EXIT = 71                   # the bootstrap could not set the limits (reported as "crash")
BOOT_MEMORY_EXIT = 72                   # a MemoryError reached the bootstrap (reported as "memory")
_EXIT = {"CERTIFIED": 0, "REJECTED": 1, "UNRESOLVED": 2}
# argv: [-c, package parent, memory bytes, CPU seconds, check, ...]. The limits are set by the child itself, after
# the interpreter has started and before the checker is imported; a MemoryError that escapes the checker's command
# line ends the child at once with BOOT_MEMORY_EXIT (os._exit: nothing buffered is flushed, so no partial verdict).
_BOOTSTRAP = (
    "import os, sys\n"
    "try:\n"
    "    import resource\n"
    "    m, c = int(sys.argv[2]), int(sys.argv[3])\n"
    "    resource.setrlimit(resource.RLIMIT_AS, (m, m))\n"
    "    resource.setrlimit(resource.RLIMIT_CPU, (c, c + 1))\n"
    "except BaseException:\n"
    f"    os._exit({BOOT_LIMITS_EXIT})\n"
    "try:\n"
    "    sys.path.insert(0, sys.argv[1])\n"
    "    from oscint_cert.__main__ import main\n"
    "    rc = main(sys.argv[4:])\n"
    "except MemoryError:\n"
    f"    os._exit({BOOT_MEMORY_EXIT})\n"
    "sys.exit(rc)\n")


@dataclass(frozen=True)
class WorkerOutcome:
    kind: str
    exit_code: int | None
    verdict: dict | None
    stderr: str
    stdout: bytes | None = None   # the child's raw standard output (None if it exceeded STDOUT_CAP or was not read)


def _kill_group(proc):
    if proc.poll() is None:  # not reaped yet: its process group id is still its own
        try:
            os.killpg(proc.pid, signal.SIGKILL)
        except ProcessLookupError:
            pass
    proc.wait()


def _run(argv, timeout_s):
    """(exit code or None, "timeout" | "overflow" | None, stdout bytes, stderr tail bytes): the child's output read
    with a bound while it runs; the child's process group is killed at the deadline or on overflow."""
    deadline = time.monotonic() + timeout_s
    proc = subprocess.Popen(argv, stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                            close_fds=True, start_new_session=True)
    out, err, stop, sel = bytearray(), bytearray(), None, None
    try:
        sel = selectors.DefaultSelector()
        for f in (proc.stdout, proc.stderr):
            os.set_blocking(f.fileno(), False)
            sel.register(f, selectors.EVENT_READ)
        while sel.get_map() and stop is None:
            left = deadline - time.monotonic()
            if left <= 0:
                stop = "timeout"
                break
            for key, _ev in sel.select(left):
                try:
                    chunk = os.read(key.fd, 1 << 16)
                except BlockingIOError:
                    continue
                if not chunk:
                    sel.unregister(key.fileobj)
                elif key.fileobj is proc.stdout:
                    out += chunk
                    if len(out) > STDOUT_CAP:
                        stop = "overflow"
                        break
                else:
                    err += chunk
                    if len(err) > STDERR_KEEP:
                        del err[:len(err) - STDERR_KEEP]
        if stop is None:  # both pipes closed: the child is ending (or closed them and runs on)
            try:
                proc.wait(timeout=max(deadline - time.monotonic(), 0))
            except subprocess.TimeoutExpired:
                stop = "timeout"
    finally:
        if stop is not None or proc.returncode is None:
            _kill_group(proc)
        if sel is not None:
            sel.close()
        proc.stdout.close()
        proc.stderr.close()
    return (None if stop == "timeout" else proc.returncode), stop, bytes(out), bytes(err)


def check_in_worker(certificate, statements, *, extra_args=(), timeout_s=60.0, memory_bytes=1 << 30):
    """Run `check <certificate> --statements <statements> [extra_args...]` in a worker; return a WorkerOutcome.

    `certificate` and `statements` are paths (`-` is not allowed for the certificate: the worker's standard input is
    closed). `extra_args` are further command-line arguments of `check` (for example the expected SHA-256 of the
    statement list). `timeout_s` is the wall-clock deadline; the CPU limit is the same number of seconds rounded up.
    `memory_bytes` is the address-space limit the child sets on itself before it imports the checker.
    """
    if certificate == "-":
        raise ValueError("the worker's standard input is closed; give the certificate as a file")
    if timeout_s <= 0 or memory_bytes <= 0:
        raise ValueError("timeout_s and memory_bytes must be positive")
    cpu = max(1, int(-(-timeout_s // 1)))
    argv = [sys.executable, "-I", "-c", _BOOTSTRAP, _PACKAGE_PARENT, str(int(memory_bytes)), str(cpu), "check",
            os.fspath(certificate), "--statements", os.fspath(statements), *extra_args]
    rc, stop, out, err = _run(argv, timeout_s)
    text = err.decode("utf-8", "replace")[-4096:]
    if stop == "timeout":
        return WorkerOutcome("timeout", None, None, text, out)
    if stop == "overflow":
        return WorkerOutcome("crash", rc, None, (text + f"\n[worker: standard output longer than {STDOUT_CAP} bytes; "
                                                        "the worker was killed]")[-4096:], None)
    if rc == BOOT_MEMORY_EXIT:
        return WorkerOutcome("memory", rc, None, text or "MemoryError", out)
    if rc in (0, 1, 2):
        try:
            verdict = json.loads(out)
        except ValueError:
            verdict = None
        if type(verdict) is dict and verdict.get("status") in _EXIT and _EXIT[verdict["status"]] == rc:
            return WorkerOutcome("verdict", rc, verdict, text, out)
        return WorkerOutcome("memory" if "MemoryError" in text else "crash", rc, None, text, out)
    if rc == 3:  # a MemoryError the checker reported as a transport error (e.g. while choosing the verdict format)
        return WorkerOutcome("memory" if "MemoryError" in text else "transport", rc, None, text, out)
    if rc == -signal.SIGXCPU:
        return WorkerOutcome("timeout", rc, None, text, out)
    if "MemoryError" in text or rc == -signal.SIGKILL:
        return WorkerOutcome("memory", rc, None, text, out)
    return WorkerOutcome("crash", rc, None, text, out)
