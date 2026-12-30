#!/usr/bin/env bash
# SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>
# SPDX-License-Identifier: Apache-2.0

set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
mkdir -p "${1:?supply an output directory}"
out=$(cd "$1" && pwd)
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
cd "${OSCINT_CHECKOUT:?set to the pinned, built checkout}"
lake env lean --root="$here" -o "$work/Decision.olean" "$here/Decision.lean" > "$out/axioms.txt"
export LEAN_PATH="$work:$(lake env printenv LEAN_PATH)"
leanchecker Decision
leanexport Decision -- Placement.endpoint_decision Placement.same_law_obstruction Placement.paired_offset_cancel > "$work/export.ndjson"
# The pinned tools print one verdict for this export. Reject an empty,
# negative or mixed verdict even when the command returns success.
check_verdict() {
    local expected=$1
    shift
    "$@" 2>&1 | tee "$work/verdict"
    if ! printf '%s\n' "$expected" | cmp -s - "$work/verdict"; then
        printf 'Unexpected verdict from %s. Expected %s\n' "$1" "$expected" >&2
        return 1
    fi
}
check_verdict 'Lean default kernel accepts the solution' leanchecker --from-export "$work/export.ndjson"
check_verdict 'con-leche: accepted 6853 declarations (--verified)' con-leche --verified "$work/export.ndjson"
sha256sum "$work/export.ndjson" | cut -d' ' -f1 > "$out/export.sha256"
wc -lc < "$work/export.ndjson"
gzip -nc "$work/export.ndjson" > "$out/export.ndjson.gz"
