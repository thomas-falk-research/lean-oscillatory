#!/usr/bin/env bash
# SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>
#
# SPDX-License-Identifier: Apache-2.0
#
# apt-install.sh PACKAGE...: `apt-get update` and `apt-get install` of the packages, bounded. A runner once hung in
# apt until the job was cancelled; here every apt-get call runs non-interactively under a time limit (SIGTERM, then
# SIGKILL 30 s later), apt retries its own downloads and waits a bounded time for the dpkg lock, and the whole script
# has one deadline, below the shortest job timeout that uses it (20 minutes), so that its failure line is printed
# before the job is cancelled. Exit 0: installed. Exit 1: not installed after the last attempt or at the deadline, or
# a needed command (sudo, timeout, apt-get) is missing. Exit 2: usage, or a limit that is not a positive integer.
# Limits, from the environment (the defaults are what CI uses): APT_ATTEMPTS (3), APT_ATTEMPT_SECONDS (120, per
# apt-get call), APT_DEADLINE_SECONDS (600, the whole script), APT_BACKOFF_SECONDS (20, times the attempt number).
set -euo pipefail
if [ "$#" -lt 1 ]; then
  echo "usage: apt-install.sh PACKAGE..." >&2
  exit 2
fi
attempts=${APT_ATTEMPTS-3}
limit=${APT_ATTEMPT_SECONDS-120}
deadline=${APT_DEADLINE_SECONDS-600}
backoff=${APT_BACKOFF_SECONDS-20}
for v in "APT_ATTEMPTS=$attempts" "APT_ATTEMPT_SECONDS=$limit" "APT_DEADLINE_SECONDS=$deadline" "APT_BACKOFF_SECONDS=$backoff"; do
  if ! [[ "${v#*=}" =~ ^[1-9][0-9]{0,5}$ ]]; then
    echo "apt-install: ${v%%=*} must be a positive decimal integer of at most 6 digits, not '${v#*=}'" >&2
    exit 2
  fi
done
fail() {
  echo "apt-install: FAILED: $1; could not install $pkgs; nothing later in this job can be trusted to have its tools" >&2
  exit 1
}
pkgs=$*
SECONDS=0
# Runs "$@" as root under the smaller of the per-call limit and the time left before the deadline.
bounded() {
  local left=$((deadline - SECONDS))
  [ "$left" -gt 0 ] || fail "the deadline of $deadline s has passed"
  sudo timeout --kill-after=30 "$((left < limit ? left : limit))" env DEBIAN_FRONTEND=noninteractive "$@"
}
apt() {
  bounded apt-get -o Acquire::Retries=3 -o Acquire::http::Timeout=30 -o Acquire::https::Timeout=30 -o DPkg::Lock::Timeout=60 "$@"
}
i=1
while :; do
  if apt update -q && apt install -y -q "$@"; then
    echo "apt-install: installed $pkgs (attempt $i of $attempts, ${SECONDS} s)"
    exit 0
  else
    status=$?
  fi
  case $status in
    124 | 137) why="stopped by the time limit" ;;
    126 | 127) fail "exit status $status: sudo, timeout or apt-get is missing or cannot be run" ;;
    *) why="apt-get failed" ;;
  esac
  echo "apt-install: attempt $i of $attempts failed with exit status $status ($why) after ${SECONDS} s" >&2
  [ "$i" -lt "$attempts" ] || fail "$attempts attempts failed"
  pause=$((i * backoff))
  [ "$((SECONDS + pause))" -lt "$deadline" ] || fail "the deadline of $deadline s leaves no time for another attempt"
  sleep "$pause"
  # an attempt stopped by the time limit can leave a package half configured
  bounded dpkg --configure -a || echo "apt-install: dpkg --configure -a failed; trying again anyway" >&2
  i=$((i + 1))
done
