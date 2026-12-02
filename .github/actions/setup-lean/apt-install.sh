#!/usr/bin/env bash
# SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>
#
# SPDX-License-Identifier: Apache-2.0
#
# apt-install.sh PACKAGE...: `apt-get update` and `apt-get install` of the packages, bounded. A runner once hung in
# apt until the job was cancelled; here every attempt runs non-interactively under a time limit (SIGTERM, then
# SIGKILL 30 s later), apt retries its own downloads and waits a bounded time for the dpkg lock, and after the last
# failed attempt the script says so and exits 1. Exit 2: usage. The limits can be set in the environment (the
# defaults are the ones CI uses): APT_ATTEMPTS (3), APT_ATTEMPT_SECONDS (300, per apt-get call), APT_BACKOFF_SECONDS
# (20, multiplied by the attempt number).
set -euo pipefail
if [ "$#" -lt 1 ]; then
  echo "usage: apt-install.sh PACKAGE..." >&2
  exit 2
fi
attempts=${APT_ATTEMPTS:-3}
limit=${APT_ATTEMPT_SECONDS:-300}
backoff=${APT_BACKOFF_SECONDS:-20}
apt() {
  sudo timeout --kill-after=30 "$limit" env DEBIAN_FRONTEND=noninteractive apt-get \
    -o Acquire::Retries=3 -o Acquire::http::Timeout=30 -o Acquire::https::Timeout=30 -o DPkg::Lock::Timeout=60 "$@"
}
i=1
while :; do
  if apt update -q && apt install -y -q "$@"; then
    echo "apt-install: installed $* (attempt $i of $attempts)"
    exit 0
  else
    status=$?
  fi
  echo "apt-install: attempt $i of $attempts failed with exit status $status (124 or 137: the ${limit} s limit)" >&2
  if [ "$i" -ge "$attempts" ]; then
    echo "apt-install: FAILED: could not install $* in $attempts attempts; nothing later in this job can be trusted to have its tools" >&2
    exit 1
  fi
  sleep $((i * backoff))
  # an attempt stopped by the time limit can leave a package half configured
  sudo timeout --kill-after=30 "$limit" env DEBIAN_FRONTEND=noninteractive dpkg --configure -a || echo "apt-install: dpkg --configure -a failed; trying again anyway" >&2
  i=$((i + 1))
done
