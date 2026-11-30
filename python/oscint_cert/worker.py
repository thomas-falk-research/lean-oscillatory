# SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>
#
# SPDX-License-Identifier: Apache-2.0
"""Run `check` in a separate worker process with a deadline and a memory limit (POSIX).

The checker's transport limits bound bytes, not time (contract 0.2, section 5, "Time"): a stalled pipe or a FIFO
with no writer blocks it indefinitely, and nothing inside the checker can prevent that. This module is the caller's
side of that boundary, outside the checker: it starts `python -I` on this package's command line in a child process
with standard input closed, an address-space limit (RLIMIT_AS) and a CPU-time limit (RLIMIT_CPU), kills the child's
process group at the wall-clock deadline, and reports what happened as a `WorkerOutcome`.

A worker failure is never a verdict. `outcome.kind` is one of:
  "verdict"    the checker printed a verdict (exit 0, 1 or 2); `outcome.verdict` is the parsed verdict object;
  "transport"  exit 3: a command-line, transport or registry error; no verdict (the checker's own message is in
               `outcome.stderr`);
  "timeout"    the wall-clock deadline passed; the worker was killed; no verdict;
  "memory"     the worker ran out of memory (MemoryError, or killed by the kernel); no verdict;
  "crash"      any other end (a signal, an unexpected exit code, a verdict that does not parse); no verdict.
Under a very small address-space limit CPython can die with SIGSEGV while starting (observed at 8 and 24 MiB);
that is reported as "crash". Only "verdict" carries a status. A consumer must treat every other kind as "the certificate was not examined", never
as REJECTED or UNRESOLVED.
"""
import json
import os
import resource
import signal
import subprocess
import sys
from dataclasses import dataclass

_PACKAGE_PARENT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
_LAUNCH = ("import sys; sys.path.insert(0, sys.argv[1]); from oscint_cert.__main__ import main; "
           "sys.exit(main(sys.argv[2:]))")
STDOUT_CAP = 16 << 20                   # a verdict is bounded (contract 0.2, section 5); this cap is only a backstop


@dataclass(frozen=True)
class WorkerOutcome:
    kind: str
    exit_code: int | None
    verdict: dict | None
    stderr: str


def _limits(memory_bytes, cpu_seconds):
    def apply():
        os.setsid()                                            # its own process group, killed as a whole
        resource.setrlimit(resource.RLIMIT_AS, (memory_bytes, memory_bytes))
        resource.setrlimit(resource.RLIMIT_CPU, (cpu_seconds, cpu_seconds + 1))
    return apply


def check_in_worker(certificate, statements, *, extra_args=(), timeout_s=60.0, memory_bytes=1 << 30):
    """Run `check <certificate> --statements <statements> [extra_args...]` in a worker; return a WorkerOutcome.

    `certificate` and `statements` are paths (`-` is not allowed for the certificate: the worker's standard input is
    closed). `extra_args` are further command-line arguments of `check` (for example the expected SHA-256 of the
    statement list). `timeout_s` is the wall-clock deadline; the CPU limit is the same number of seconds rounded up.
    """
    if certificate == "-":
        raise ValueError("the worker's standard input is closed; give the certificate as a file")
    if timeout_s <= 0 or memory_bytes <= 0:
        raise ValueError("timeout_s and memory_bytes must be positive")
    argv = [sys.executable, "-I", "-c", _LAUNCH, _PACKAGE_PARENT, "check", os.fspath(certificate), "--statements",
            os.fspath(statements), *extra_args]
    proc = subprocess.Popen(argv, stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                            preexec_fn=_limits(memory_bytes, max(1, int(-(-timeout_s // 1)))), close_fds=True)
    try:
        out, err = proc.communicate(timeout=timeout_s)
    except subprocess.TimeoutExpired:
        try:
            os.killpg(proc.pid, signal.SIGKILL)
        except ProcessLookupError:
            pass
        out, err = proc.communicate()
        return WorkerOutcome("timeout", None, None, err.decode("utf-8", "replace")[-4096:])
    text = err.decode("utf-8", "replace")[-4096:]
    rc = proc.returncode
    if rc in (0, 1, 2):
        if len(out) > STDOUT_CAP:
            return WorkerOutcome("crash", rc, None, text)
        try:
            verdict = json.loads(out)
        except ValueError:
            return WorkerOutcome("crash", rc, None, text)
        if type(verdict) is not dict or verdict.get("status") not in ("CERTIFIED", "REJECTED", "UNRESOLVED"):
            return WorkerOutcome("crash", rc, None, text)
        return WorkerOutcome("verdict", rc, verdict, text)
    if rc == 3:
        return WorkerOutcome("transport", rc, None, text)
    if "MemoryError" in text or rc in (-signal.SIGKILL, -signal.SIGSEGV):
        return WorkerOutcome("memory" if "MemoryError" in text or rc == -signal.SIGKILL else "crash", rc, None, text)
    return WorkerOutcome("crash", rc, None, text)
