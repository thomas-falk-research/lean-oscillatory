#!/usr/bin/env bash
# SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>
#
# SPDX-License-Identifier: Apache-2.0

# Publish a release that release-candidate.yml prepared, checking everything before anything becomes public
# (a published release is archived by Zenodo with a permanent DOI, so the checks of post-release.yml come too late
# to stop a mistake). Run by the owner from a clone of the repository checked out at the release commit, with `gh`
# logged in:
#   tools/publish_release.sh vX.Y.Z <commit> <release-candidate run id> [--dry-run]
#   tools/publish_release.sh --body vX.Y.Z <commit> <run id> <owner/repo>   # the release body (release-candidate.yml)
#   tools/publish_release.sh --self-test     # the offline checks against planted defects (no network)
#   tools/publish_release.sh --requirements  # check the tools below and print what is missing (no network)
# Requirements, checked before anything else is done (macOS as shipped is enough, plus git and gh): bash 3.2 or
# newer; git; gh (GitHub CLI, logged in) with `gh attestation` (2.49 or newer); one SHA-256 tool out of sha256sum,
# shasum and openssl (the first that hashes two known inputs correctly is used); and the standard tools awk, cmp,
# find, grep, mktemp, rm, sed, sort, tr and wc (--self-test also uses basename, cat, chmod, cp, cut, dirname, mkdir
# and mv, and does not need gh). Only POSIX options are used: GNU coreutils and findutils are not needed on macOS.
# The release-candidate run summary prints the exact commands. Before anything is created it checks that:
# - the run is a successful release-candidate dispatch on main for exactly <commit>, and <commit> is on origin/main;
# - the run's artifact has exactly the three assets, they match SHA256SUMS, and they equal the files of <commit>;
# - the release body is byte for byte the body that --body builds from <commit>'s release notes;
# - each asset's attestation was signed by release-candidate.yml, from refs/heads/main, for <commit>;
# - no release vX.Y.Z exists (not even a draft), and a tag vX.Y.Z, local or on origin, is annotated and points at
#   <commit> if it exists (a resumed run).
# --dry-run stops there. Otherwise it creates and pushes the annotated tag if needed, checks that origin's tag points
# at <commit>, creates the release as a draft with the checked files, checks that the draft has exactly the three
# assets, and only then publishes it.
case ${BASH_VERSION:-} in
  ''|[12].*|3.[01].*)
    echo "publish: STOP: this script needs bash 3.2 or newer (found: ${BASH_VERSION:-not bash}); run it as: bash $0 ..." >&2
    exit 1 ;;
esac
set -euo pipefail
LC_ALL=C; export LC_ALL   # byte-wise patterns, ranges and sorting, whatever the caller's locale

ASSETS=(SHA256SUMS oscint_check.py statements.json)
NL='
'
CR=$(printf '\r')

die() { echo "publish: STOP: $*" >&2; exit 1; }

# ---- portable pieces (POSIX options only; the self-test compares each with the GNU form it replaced) ----

# sha256_with TOOL FILE: FILE's SHA-256 in lowercase hex by TOOL (sha256sum, shasum or openssl), or status 1. The file
# goes in on standard input, so no tool ever parses or escapes its name.
sha256_with() {
  local out
  case $1 in
    sha256sum) out=$({ sha256sum < "$2"; } 2>/dev/null) || return 1; out=${out%% *} ;;
    shasum) out=$({ shasum -a 256 < "$2"; } 2>/dev/null) || return 1; out=${out%% *} ;;
    openssl) out=$({ openssl dgst -sha256 < "$2"; } 2>/dev/null) || return 1; out=${out##* } ;;
    *) return 1 ;;
  esac
  case $out in ''|*[!0-9a-f]*) return 1 ;; esac
  [ "${#out}" -eq 64 ] || return 1
  printf '%s\n' "$out"
}

# sha256_known TOOL DIR: does TOOL give the right digest of the empty input and of "abc" (FIPS 180-4)? DIR is scratch.
sha256_known() {
  : > "$2/kat-empty" && printf abc > "$2/kat-abc" || return 1
  [ "$(sha256_with "$1" "$2/kat-empty")" = e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855 ] \
    && [ "$(sha256_with "$1" "$2/kat-abc")" = ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad ]
}

# pick_sha256: set SHA256_TOOL to the first of sha256sum, shasum, openssl that passes the known-answer test
SHA256_TOOL=
pick_sha256() {
  local d tool
  SHA256_TOOL=
  d=$(mktemp -d "${TMPDIR:-/tmp}/publish-kat.XXXXXX" 2>/dev/null) || return 1
  for tool in sha256sum shasum openssl; do
    if sha256_known "$tool" "$d"; then SHA256_TOOL=$tool; break; fi
  done
  rm -rf "$d"
  [ -n "$SHA256_TOOL" ]
}

sha256_file() { sha256_with "$SHA256_TOOL" "$1"; }

# write_sums FILE...: checksum lines as `sha256sum FILE...` writes them for plain names (digest, two spaces, name)
write_sums() {
  local f h
  for f in "$@"; do
    h=$(sha256_file "$f") || { echo "publish: cannot hash $f" >&2; return 1; }
    printf '%s  %s\n' "$h" "$f"
  done
}

# verify_sums FILE: check the files named in the checksum list FILE, in the current directory; silent on success.
# It replaces `sha256sum --strict --quiet -c FILE` and fails wherever that fails: a line that is not a checksum
# line, a missing or unreadable file, a wrong digest, a list without any checksum line. It is stricter in that every
# line must be exactly 64 lowercase hex digits, two spaces and a name of letters, digits, `.`, `_` and `-` that
# starts with a letter, a digit or `_` and has no `..`: so blank lines, CRLF line endings and comment lines (which
# GNU sha256sum 9 accepts even with --strict), uppercase digests, the `*` binary marker, BSD-style
# `SHA256 (name) = …` lines, backslash-escaped names, names with a directory part, and a name listed twice are
# refused too. Every problem is reported; status 1 if any.
verify_sums() {
  local sums=$1 line hash name got n=0 bad=0 seen=$NL
  if [ ! -f "$sums" ]; then echo "publish: $sums: no such checksum list" >&2; return 1; fi
  if [ $(($(tr -d '\000' < "$sums" | wc -c))) -ne $(($(wc -c < "$sums"))) ]; then  # $(()): BSD wc pads its count
    echo "publish: $sums: contains a NUL byte" >&2; return 1
  fi
  while IFS= read -r line || [ -n "$line" ]; do
    n=$((n + 1))
    hash=${line%%  *}; name=${line#*  }
    if [ "$line" != "$hash  $name" ] || [ "${#hash}" -ne 64 ]; then
      case $line in
        '') echo "publish: $sums: line $n: blank line" >&2 ;;
        *"$CR") echo "publish: $sums: line $n: improperly formatted (carriage return at the end of the line)" >&2 ;;
        *) echo "publish: $sums: line $n: improperly formatted" >&2 ;;
      esac
      bad=1; continue
    fi
    case $hash in *[!0-9a-f]*) echo "publish: $sums: line $n: improperly formatted (digest)" >&2; bad=1; continue ;; esac
    case $name in
      *"$CR") echo "publish: $sums: line $n: improperly formatted (carriage return at the end of the line)" >&2; bad=1; continue ;;
      */*|*..*) echo "publish: $sums: line $n: the name has a directory part or '..'" >&2; bad=1; continue ;;
      ''|[!A-Za-z0-9_]*|*[!A-Za-z0-9._-]*) echo "publish: $sums: line $n: improperly formatted (name)" >&2; bad=1; continue ;;
    esac
    case $seen in *"$NL$name$NL"*) echo "publish: $sums: line $n: $name is listed twice" >&2; bad=1; continue ;; esac
    seen=$seen$name$NL
    if [ ! -f "$name" ]; then echo "publish: $name: no such file" >&2; bad=1; continue; fi
    if ! got=$(sha256_file "$name"); then echo "publish: $name: cannot be hashed" >&2; bad=1; continue; fi
    if [ "$got" != "$hash" ]; then echo "publish: $name: FAILED (SHA-256 is $got)" >&2; bad=1; fi
  done < "$sums"
  if [ "$n" -eq 0 ]; then echo "publish: $sums: no checksum lines" >&2; return 1; fi
  return "$bad"
}
# list_tree DIR: every entry below DIR (files and directories, hidden ones too), relative to DIR, one per line, in
# byte order: the output of `find . -mindepth 1 -printf '%P\n' | LC_ALL=C sort` in DIR, for names without a newline.
# A name with a newline cannot be told from two names in such a list (the GNU form printed it as two lines), so it is
# refused: status 1.
list_tree() {
  local odd
  [ -d "$1" ] || { echo "publish: $1 is not a directory" >&2; return 1; }
  odd=$(cd "$1" && find . -name "*$NL*" -print) || return 1
  if [ -n "$odd" ]; then echo "publish: a file name under $1 contains a newline" >&2; return 1; fi
  (cd "$1" && find . ! -name . -print) | sed 's|^\./||' | LC_ALL=C sort
}

# require MODE: stop, before anything else is done, unless every tool MODE needs is there and works. MODE is publish,
# self-test or body (the release body needs git, awk and grep only: release-candidate.yml builds it).
require() {
  local mode=$1 t tools missing=''
  case $mode in
    body) tools="git awk grep" ;;
    self-test) tools="git awk basename cat chmod cmp cp cut dirname find grep mkdir mktemp mv rm sed sort tr wc" ;;
    *) tools="git gh awk cmp find grep mktemp rm sed sort tr wc" ;;
  esac
  for t in $tools; do
    command -v "$t" >/dev/null 2>&1 && continue
    case $t in
      git) missing="$missing  - git: not found (macOS: xcode-select --install, or brew install git)$NL" ;;
      gh) missing="$missing  - gh: not found (GitHub CLI 2.49 or newer; macOS: brew install gh; then gh auth login)$NL" ;;
      *) missing="$missing  - $t: not found (a standard tool; part of macOS and of every Linux base system)$NL" ;;
    esac
  done
  if command -v grep >/dev/null 2>&1 && ! printf 'v1.22.333\n' | grep -qxE 'v[0-9]+\.[0-9]+\.[0-9]{3}' 2>/dev/null; then
    missing="$missing  - grep: does not support -E with -x and {n} repetition (POSIX grep is needed)$NL"
  fi
  if command -v awk >/dev/null 2>&1 && [ "$(printf 'a b\n' | awk -v r=b '$2 == r { print $1 }' 2>/dev/null)" != a ]; then
    missing="$missing  - awk: does not run a POSIX program with -v (POSIX awk is needed)$NL"
  fi
  if [ "$mode" != body ]; then
    if ! pick_sha256; then
      missing="$missing  - a SHA-256 tool: none of sha256sum, shasum -a 256 and openssl dgst -sha256 gives the right digest of a known input (shasum ships with macOS; or brew install openssl) [mktemp -d must work too]$NL"
    fi
  fi
  if [ "$mode" = publish ] && command -v gh >/dev/null 2>&1; then
    if ! GH_NO_UPDATE_NOTIFIER=1 gh attestation verify --help >/dev/null 2>&1; then
      missing="$missing  - gh: has no 'gh attestation verify' (GitHub CLI 2.49 or newer is needed; macOS: brew upgrade gh)$NL"
    fi
  fi
  if [ -n "$missing" ]; then
    printf 'publish: STOP: requirements not met; nothing was done:\n%s' "$missing" >&2
    exit 1
  fi
}

# body TAG COMMIT RUN REPO: the release body, from docs/release-notes/TAG.md at COMMIT: two lines naming the commit,
# the run and the attestation check, then the notes from the "A minor/patch/major release" paragraph up to, not
# including, "## Publishing"
body() {
  local tag=$1 sha=$2 run=$3 repo=$4 notes part
  notes=$(git show "$sha:docs/release-notes/$tag.md") || die "no docs/release-notes/$tag.md at $sha"
  grep -q '^## Publishing' <<<"$notes" || die "docs/release-notes/$tag.md has no '## Publishing' section"
  part=$(awk '/^## Publishing/ { exit } /^A (minor|patch|major) release/ { on = 1 } on' <<<"$notes")
  [ -n "$part" ] || die "docs/release-notes/$tag.md has no paragraph starting 'A minor/patch/major release'"
  grep -q '^## Statement changes' <<<"$part" || die "the release body would have no '## Statement changes' section"
  # shellcheck disable=SC2016  # the backticks are Markdown, not command substitution
  printf 'Release commit: `%s` — checked by release-candidate run %s (full replay and CI on this commit).\n' "$sha" "$run"
  # shellcheck disable=SC2016
  printf 'Assets: `SHA256SUMS`; provenance: `gh attestation verify <asset> --repo %s --signer-workflow %s/.github/workflows/release-candidate.yml --source-ref refs/heads/main --source-digest %s`.\n\n' \
    "$repo" "$repo" "$sha"
  printf '%s\n' "$part"
}

# check_assets DIR TAG COMMIT RUN REPO: DIR is the downloaded artifact (dist/ and body/); COMMIT is in this clone
check_assets() {
  local dir=$1 tag=$2 sha=$3 run=$4 repo=$5 got want expect
  if [ ! -d "$dir/dist" ] || [ ! -f "$dir/body/notes.md" ]; then die "$dir has no dist/ or body/notes.md"; fi
  # compared as lists of lines, so a name with a space cannot stand for two names
  got=$(list_tree "$dir/dist") || die "cannot list the assets in $dir/dist"
  want=$(printf '%s\n' "${ASSETS[@]}" | LC_ALL=C sort)
  [ "$got" = "$want" ] \
    || die "the assets are [$(printf '%s\n' "$got" | tr '\n' ' ')], not exactly [$(printf '%s\n' "$want" | tr '\n' ' ')]"
  [ "$(awk '{print $2}' "$dir/dist/SHA256SUMS" | LC_ALL=C sort | tr '\n' ' ')" = "oscint_check.py statements.json " ] \
    || die "SHA256SUMS does not list exactly oscint_check.py and statements.json"
  (cd "$dir/dist" && verify_sums SHA256SUMS) || die "an asset does not match SHA256SUMS"
  git show "$sha:stamps/statements.json" | cmp -s - "$dir/dist/statements.json" \
    || die "statements.json is not stamps/statements.json of $sha"
  git show "$sha:tools/oscint_check.py" | cmp -s - "$dir/dist/oscint_check.py" \
    || die "oscint_check.py is not tools/oscint_check.py of $sha"
  expect=$(mktemp "${TMPDIR:-/tmp}/release-body.XXXXXX"); body "$tag" "$sha" "$run" "$repo" > "$expect"
  cmp -s "$expect" "$dir/body/notes.md" || { rm -f "$expect"; die "the release body is not the one built from $sha's notes"; }
  rm -f "$expect"
}

# tag_on_origin TAG: the commit origin's annotated tag TAG points at (empty if there is no such tag); stops on a
# lightweight tag, whose ls-remote has no peeled line
tag_on_origin() {
  local lines direct peeled
  lines=$(git ls-remote origin "refs/tags/$1" "refs/tags/$1^{}")
  direct=$(awk -v r="refs/tags/$1" '$2 == r { print $1 }' <<<"$lines")
  peeled=$(awk -v r="refs/tags/$1^{}" '$2 == r { print $1 }' <<<"$lines")
  if [ -n "$direct" ] && [ -z "$peeled" ]; then die "origin's tag $1 is lightweight; a release tag must be annotated"; fi
  printf '%s' "$peeled"
}

publish() {
  local tag=$1 sha=$2 run=$3 dry=${4:-} repo dir info remote out f
  echo "$tag" | grep -qxE 'v[0-9]+\.[0-9]+\.[0-9]+' || die "'$tag' is not vX.Y.Z"
  echo "$sha" | grep -qxE '[0-9a-f]{40}' || die "'$sha' is not a full commit hash"
  echo "$run" | grep -qxE '[0-9]+' || die "'$run' is not a run id"
  [ -z "$dry" ] || [ "$dry" = --dry-run ] || die "unknown option '$dry'"
  repo=$(gh repo view --json nameWithOwner -q .nameWithOwner)
  echo "publish: $tag of $repo at $sha from release-candidate run $run${dry:+ (dry run)}"

  git fetch -q origin main --tags
  git cat-file -e "$sha^{commit}" || die "$sha is not in this clone after fetching origin"
  git merge-base --is-ancestor "$sha" origin/main || die "$sha is not on origin/main"

  info=$(gh run view "$run" --repo "$repo" --json workflowName,headBranch,headSha,event,status,conclusion \
           -q '[.workflowName, .headBranch, .headSha, .event, .status, .conclusion] | join(" ")')
  [ "$info" = "release-candidate main $sha workflow_dispatch completed success" ] \
    || die "run $run is '$info', not a successful release-candidate dispatch on main for $sha"

  dir=$(mktemp -d "${TMPDIR:-/tmp}/release-$tag.XXXXXX")   # fresh on every run, so the assets come from run $run
  gh run download "$run" --repo "$repo" -n "release-$tag" -D "$dir"
  echo "publish: assets of run $run in $dir"
  check_assets "$dir" "$tag" "$sha" "$run" "$repo"
  for f in "${ASSETS[@]}"; do
    gh attestation verify "$dir/dist/$f" --repo "$repo" \
      --signer-workflow "$repo/.github/workflows/release-candidate.yml" \
      --source-ref refs/heads/main --source-digest "$sha" >/dev/null \
      || die "the attestation of $f is not release-candidate.yml's on main for $sha"
  done
  echo "publish: ok: assets, SHA256SUMS, release body and attestations"

  if out=$(gh release view "$tag" --repo "$repo" --json isDraft -q .isDraft 2>&1); then
    die "release $tag already exists (draft: $out); if it is a draft left by an interrupted run, check and delete it"
  elif ! grep -qi 'release not found' <<<"$out"; then
    die "cannot tell whether release $tag exists: $out"
  fi
  if git rev-parse -q --verify "refs/tags/$tag" >/dev/null; then
    [ "$(git cat-file -t "refs/tags/$tag")" = tag ] || die "the local tag $tag is lightweight; delete it (git tag -d $tag)"
    [ "$(git rev-parse "refs/tags/$tag^{commit}")" = "$sha" ] || die "the local tag $tag points elsewhere; delete it"
  fi
  remote=$(tag_on_origin "$tag")
  [ -z "$remote" ] || [ "$remote" = "$sha" ] || die "tag $tag already exists on origin at $remote, not $sha"
  if [ -n "$dry" ]; then echo "publish: dry run: every check passed; nothing was tagged or published"; return 0; fi

  if [ -z "$remote" ]; then
    git rev-parse -q --verify "refs/tags/$tag" >/dev/null || git tag -a "$tag" "$sha" -m "OscInt $tag"
    git push origin "refs/tags/$tag"
  fi
  [ "$(tag_on_origin "$tag")" = "$sha" ] || die "origin's tag $tag does not point at $sha"

  gh release create "$tag" --repo "$repo" --draft --verify-tag --title "OscInt $tag" --notes-file "$dir/body/notes.md" \
    "$dir/dist/statements.json" "$dir/dist/oscint_check.py" "$dir/dist/SHA256SUMS"
  [ "$(gh release view "$tag" --repo "$repo" --json assets -q '[.assets[].name] | sort | join(" ")')" \
    = "${ASSETS[*]}" ] || die "the draft release $tag does not have exactly the assets ${ASSETS[*]}; it stays a draft"
  gh release edit "$tag" --repo "$repo" --draft=false
  [ "$(gh release view "$tag" --repo "$repo" --json isDraft -q .isDraft)" = false ] || die "release $tag is still a draft"
  echo "publish: $tag published; post-release.yml now runs its checks, the consumer build and the pins pull request"
}

# ---- self-test ----

ST_DIR=
st_fail() { echo "publish_release self-test: FAIL: $*"; ST_RC=1; }

# gnu_forms: are the GNU forms this script used until v0.8.0 available here (GNU find and GNU sha256sum)?
gnu_forms() {
  local d=$ST_DIR/gnu-probe
  rm -rf "$d"; mkdir -p "$d"; : > "$d/f"
  (cd "$d" && find . -mindepth 1 -printf '%P\n' >/dev/null 2>&1) || return 1
  (cd "$d" && sha256sum f > S 2>/dev/null && sha256sum --strict --quiet -c S >/dev/null 2>&1) || return 1
}

# st_portable GNU: the portable pieces. GNU is 1 if the GNU forms are available: then each piece is also compared with
# the GNU form it replaced. Counts its checks in ST_EQ (comparisons with GNU) and ST_NEG (refusals).
st_portable() {
  local gnu=$1 d=$ST_DIR/p tool h ref name rc_new rc_gnu err case_name expect agree
  rm -rf "$d"; mkdir -p "$d/tree/sub" "$d/tree/emptyd" "$d/empty" "$d/sums"

  # 1. digests: every tool that passes the known-answer test agrees with the chosen one, on any content and name
  printf 'x\n' > "$d/tree/a b"; printf 'y' > "$d/tree/-dash"; : > "$d/tree/.hidden"
  printf '\000\001\377\n\r\n' > "$d/tree/sub/inner file"; printf 'z\n' > "$d/tree/sub/-x"
  printf 't\n' > "$d/tree/tab$(printf '\t')name"; printf 'b\n' > "$d/tree/back\\slash"; printf 's\n' > "$d/tree/star*"
  printf 'u\n' > "$d/tree/$(printf '\303\274n\303\257')"; printf 'q\n' > "$d/tree/ lead and trail "
  for name in "a b" "-dash" ".hidden" "sub/inner file" "sub/-x" "back\\slash"; do
    ref=$(sha256_file "$d/tree/$name") || { st_fail "cannot hash '$name' with $SHA256_TOOL"; continue; }
    for tool in sha256sum shasum openssl; do
      sha256_known "$tool" "$d" || continue
      h=$(sha256_with "$tool" "$d/tree/$name") || h=failed
      [ "$h" = "$ref" ] || st_fail "$tool and $SHA256_TOOL disagree on '$name'"
    done
    if [ "$gnu" -eq 1 ]; then
      h=$(cd "$d/tree" && sha256sum -- "$name" | sed 's/^\\//' | cut -c1-64)
      if [ "$h" = "$ref" ]; then ST_EQ=$((ST_EQ + 1)); else st_fail "GNU sha256sum and sha256_file disagree on '$name'"; fi
    fi
  done
  rm -f "$d/kat-empty" "$d/kat-abc"
  sha256_with sha256sum "$d/no-such-file" >/dev/null 2>&1 && st_fail "sha256_with hashed a missing file"
  sha256_with md5 "$d/tree/a b" >/dev/null 2>&1 && st_fail "sha256_with accepted an unknown tool"

  # 2. the listing: byte-identical to the GNU form, also for names with a space, a leading dash, a tab, a backslash,
  #    a glob character, non-ASCII bytes, hidden files, subdirectories and an empty directory
  for name in tree empty; do
    list_tree "$d/$name" > "$d/list.new" 2>/dev/null || st_fail "list_tree failed on the fixture '$name'"
    if [ "$gnu" -eq 1 ]; then
      (cd "$d/$name" && find . -mindepth 1 -printf '%P\n' | LC_ALL=C sort) > "$d/list.gnu"
      if cmp -s "$d/list.gnu" "$d/list.new"; then ST_EQ=$((ST_EQ + 1)); else st_fail "list_tree differs from the GNU form on '$name'"; fi
    fi
  done
  [ $(($(wc -l < "$d/list.new"))) -eq 0 ] || st_fail "list_tree lists something in an empty directory"
  list_tree "$d/tree" > "$d/list.new"
  [ $(($(wc -l < "$d/list.new"))) -eq 12 ] || st_fail "list_tree does not list the 12 entries of the fixture"
  grep -qx -- '-dash' "$d/list.new" && grep -qx 'sub/inner file' "$d/list.new" && grep -qx 'emptyd' "$d/list.new" \
    || st_fail "list_tree misses an entry of the fixture"
  #    a name with a newline: the GNU form printed it as two lines (two names); list_tree refuses it
  mkdir -p "$d/nl"; : > "$d/nl/one${NL}two"
  if err=$(list_tree "$d/nl" 2>&1 >/dev/null); then st_fail "list_tree accepted a name with a newline"
  else
    ST_NEG=$((ST_NEG + 1)); case $err in *newline*) ;; *) st_fail "list_tree refused a newline name without saying why" ;; esac
  fi
  if err=$(list_tree "$d/absent" 2>&1 >/dev/null); then st_fail "list_tree accepted a missing directory"; else ST_NEG=$((ST_NEG + 1)); fi

  # 3. the checksum list: written as GNU sha256sum writes it
  printf 'one\n' > "$d/sums/a.txt"; printf 'two\n' > "$d/sums/b_2.json"; printf 'out\n' > "$d/outside"
  (cd "$d/sums" && write_sums a.txt b_2.json > "$d/good")
  if [ "$gnu" -eq 1 ]; then
    (cd "$d/sums" && sha256sum a.txt b_2.json) > "$d/good.gnu"
    if cmp -s "$d/good" "$d/good.gnu"; then ST_EQ=$((ST_EQ + 1)); else st_fail "write_sums differs from GNU sha256sum"; fi
  fi
  h=$(sha256_file "$d/sums/a.txt"); ref=$(sha256_file "$d/outside")

  # 4. the verifier. Each case: name, expected status of verify_sums, whether GNU `--strict --quiet -c` must give the
  #    same status ("same") or accepts what verify_sums refuses on purpose ("stricter"), the message expected.
  #    Never may verify_sums accept what the GNU form refuses.
  vcase() {
    case_name=$1; expect=$2; agree=$3
    rc_new=0; err=$(cd "$d/sums" && verify_sums ../S 2>&1) || rc_new=1
    [ "$rc_new" -eq "$expect" ] || st_fail "verify_sums: $case_name (exit $rc_new, want $expect)"
    if [ "$expect" -eq 1 ]; then
      ST_NEG=$((ST_NEG + 1))
      case $err in *"$4"*) ;; *) st_fail "verify_sums: $case_name: the message '$err' does not say '$4'" ;; esac
    elif [ -n "$err" ]; then st_fail "verify_sums: $case_name: not silent on success ('$err')"
    fi
    if [ "$gnu" -eq 1 ]; then
      rc_gnu=0; (cd "$d/sums" && sha256sum --strict --quiet -c ../S) >/dev/null 2>&1 || rc_gnu=1
      if [ "$rc_gnu" -eq 1 ] && [ "$rc_new" -eq 0 ]; then st_fail "verify_sums: $case_name: weaker than the GNU form"; fi
      if [ "$agree" = same ] && [ "$rc_gnu" -ne "$rc_new" ]; then
        st_fail "verify_sums: $case_name: GNU form exits $rc_gnu, verify_sums $rc_new"
      fi
      if [ "$agree" = stricter ] && [ "$rc_gnu" -ne 0 ]; then
        st_fail "verify_sums: $case_name: expected the GNU form to accept this (it exits $rc_gnu)"
      fi
      ST_EQ=$((ST_EQ + 1))
    fi
  }
  cp "$d/good" "$d/S"; vcase "clean list" 0 same ''
  printf '%s  a.txt' "$h" > "$d/S"; vcase "no newline at the end" 0 same ''
  { printf '%s  a.txt\n' "$ref"; sed 1d "$d/good"; } > "$d/S"; vcase "wrong hash" 1 same 'FAILED'
  { cat "$d/good"; printf '%s  c.txt\n' "$h"; } > "$d/S"; vcase "missing file" 1 same 'no such file'
  { cat "$d/good"; printf 'not a checksum line\n'; } > "$d/S"; vcase "malformed line" 1 same 'improperly formatted'
  { printf '%s  a.txt\n' "$(printf '%s' "$h" | cut -c1-63)"; } > "$d/S"; vcase "short digest" 1 same 'improperly formatted'
  { printf '%s  a.txt\n' "$(printf '%s' "$h" | sed 's/.$/g/')"; } > "$d/S"; vcase "digest with a non-hex digit" 1 same 'improperly formatted'
  { cat "$d/good"; printf '\n'; } > "$d/S"; vcase "extra blank line" 1 stricter 'blank line'
  { printf '\n'; cat "$d/good"; } > "$d/S"; vcase "blank line first" 1 stricter 'blank line'
  sed "s/\$/$CR/" "$d/good" > "$d/S"; vcase "CRLF line endings" 1 stricter 'carriage return'
  : > "$d/S"; vcase "empty list" 1 same 'no checksum lines'
  { cat "$d/good"; printf '%s  ../outside\n' "$ref"; } > "$d/S"; vcase "path with .." 1 stricter "'..'"
  { cat "$d/good"; printf '%s  ./a.txt\n' "$h"; } > "$d/S"; vcase "path with a directory part" 1 stricter 'directory part'
  { cat "$d/good"; printf '%s  a.txt\n' "$h"; } > "$d/S"; vcase "duplicate entry" 1 stricter 'listed twice'
  tr 'a-f' 'A-F' < "$d/good" | sed 's/A\.txt/a.txt/; s/B_2/b_2/' > "$d/S"; vcase "uppercase digest" 1 stricter 'improperly formatted'
  sed 's/  / */' "$d/good" > "$d/S"; vcase "binary marker" 1 stricter 'improperly formatted'
  { printf '# comment\n'; cat "$d/good"; } > "$d/S"; vcase "comment line" 1 stricter 'improperly formatted'
  printf 'SHA256 (a.txt) = %s\n' "$h" > "$d/S"; vcase "BSD-style line" 1 stricter 'improperly formatted'
  printf 'd\n' > "$d/sums/-n"; printf '%s  -n\n' "$(sha256_file "$d/sums/-n")" > "$d/S"; vcase "name with a leading dash" 1 stricter 'improperly formatted'
  printf 'e\n' > "$d/sums/a b"; printf '%s  a b\n' "$(sha256_file "$d/sums/a b")" > "$d/S"; vcase "name with a space" 1 stricter 'improperly formatted'
  printf '%s  a.txt\n\000' "$h" > "$d/S"; vcase "NUL byte" 1 any 'NUL'
  rm -f "$d/S"; vcase "no list" 1 same 'no such checksum list'
}

# st_shims DIR MODE: a PATH directory of scripts that refuse GNU-only options as the BSD tools of macOS do. MODE says
# what the SHA-256 tools are: gnu-options-refused (sha256sum without --strict/--quiet/--check), no-sha256sum (as on
# macOS before 15: shasum only), openssl-only.
st_shims() {
  local dir=$1 mode=$2 tool real
  rm -rf "$dir"; mkdir -p "$dir"
  shim() {  # tool, sh code deciding on "$a" (one argument), message
    real=$(command -v "$1") || return 0
    printf '#!/bin/sh\nfor a in "$@"; do case $a in %s) echo "%s: illegal option -- $a (simulated BSD userland)" >&2; exit 1 ;; esac; done\nexec %s "$@"\n' \
      "$2" "$1" "$real" > "$dir/$1"
    chmod +x "$dir/$1"
  }
  absent() { printf '#!/bin/sh\necho "%s: command not found (simulated)" >&2\nexit 127\n' "$1" > "$dir/$1"; chmod +x "$dir/$1"; }
  shim find '-printf|-fprintf|-printf0|-regextype|-mindepth=*'
  shim stat '-c|--*'
  shim date '-d|--*'
  shim readlink '-f|--*'
  # BSD sed: -i takes the backup suffix as its own argument, so `sed -i SCRIPT FILE` runs FILE as the script and fails
  real=$(command -v sed)
  printf '#!/bin/sh\ncase ${1-} in -i) echo "sed: 1: invalid command code (simulated BSD userland: -i needs a suffix argument)" >&2; exit 1 ;; --*) echo "sed: illegal option -- $1" >&2; exit 1 ;; esac\nexec %s "$@"\n' "$real" > "$dir/sed"
  chmod +x "$dir/sed"
  case $mode in
    gnu-options-refused) shim sha256sum '--*' ;;
    no-sha256sum) absent sha256sum ;;
    openssl-only) absent sha256sum; absent shasum ;;
  esac
}

# st_simulated: run the whole self-test again under each simulated userland, after checking that the GNU forms this
# script used until v0.8.0 do fail there (so the simulation can fail a script that still uses them)
st_simulated() {
  local self=$1 mode want out rc d=$ST_DIR/sim
  mkdir -p "$d/work"; : > "$d/work/f"; printf 'x\n' > "$d/work/g"
  for mode in gnu-options-refused no-sha256sum openssl-only; do
    case $mode in
      gnu-options-refused) want=sha256sum ;;
      no-sha256sum) want=shasum ;;
      *) want=openssl ;;
    esac
    if ! command -v "$want" >/dev/null 2>&1; then
      echo "publish_release self-test: note: no $want here; the simulated userland '$mode' was not run"; continue
    fi
    st_shims "$d/bin-$mode" "$mode"
    (cd "$d/work" && PATH="$d/bin-$mode:$PATH" find . -mindepth 1 -printf '%P\n') >/dev/null 2>&1 \
      && st_fail "simulated userland $mode: find -printf works, so the simulation proves nothing"
    (cd "$d/work" && write_sums g > S && PATH="$d/bin-$mode:$PATH" sha256sum --strict --quiet -c S) >/dev/null 2>&1 \
      && st_fail "simulated userland $mode: sha256sum --strict --quiet -c works, so the simulation proves nothing"
    (cd "$d/work" && PATH="$d/bin-$mode:$PATH" sed -i 's/x/y/' g) >/dev/null 2>&1 \
      && st_fail "simulated userland $mode: sed -i SCRIPT FILE works, so the simulation proves nothing"
    rc=0; out=$(PATH="$d/bin-$mode:$PATH" PUBLISH_SELF_TEST_INNER=1 "$BASH" "$self" --self-test 2>&1) || rc=$?
    if [ "$rc" -ne 0 ]; then st_fail "simulated userland $mode: the self-test exits $rc: $out"; continue; fi
    case $out in
      *"PASS"*"SHA-256 by $want"*) ST_SIM=$((ST_SIM + 1)) ;;
      *) st_fail "simulated userland $mode: expected a PASS with SHA-256 by $want, got: $out" ;;
    esac
  done
}

self_test() {
  local t sha tag=v9.9.9 run=123 repo=o/r self self_tool gnu=0 out defects=0
  self=$(cd "$(dirname "$0")" && pwd)/$(basename "$0")
  ST_RC=0; ST_EQ=0; ST_NEG=0; ST_SIM=0
  t=$(mktemp -d "${TMPDIR:-/tmp}/publish-self-test.XXXXXX"); ST_DIR=$t
  trap 'rm -rf "$ST_DIR"' EXIT
  git -C "$t" init -q repo
  mkdir -p "$t/repo/stamps" "$t/repo/tools" "$t/repo/docs/release-notes"
  echo '{"statements": []}' > "$t/repo/stamps/statements.json"; echo 'print("check")' > "$t/repo/tools/oscint_check.py"
  printf '# notes\n\nStatus: prepared.\n\nA minor release. Text.\n\n## Statement changes\n\nNone.\n\n## Publishing\n\nSteps.\n' \
    > "$t/repo/docs/release-notes/$tag.md"
  printf '# notes\n\nA minor release. Text.\n\n## Statement changes\n\nNone.\n' > "$t/repo/docs/release-notes/v9.9.8.md"
  printf '# notes\n\nA minor release. Text.\n\n## Evidence\n\n## Publishing\n' > "$t/repo/docs/release-notes/v9.9.7.md"
  git -C "$t/repo" add -A
  git -C "$t/repo" -c user.name=t -c user.email=t@t commit -q -m t
  sha=$(git -C "$t/repo" rev-parse HEAD)
  mk() {
    rm -rf "$t/a"; mkdir -p "$t/a/dist" "$t/a/body"
    cp "$t/repo/stamps/statements.json" "$t/repo/tools/oscint_check.py" "$t/a/dist/"
    (cd "$t/a/dist" && write_sums statements.json oscint_check.py > SHA256SUMS)
    (cd "$t/repo" && body "$tag" "$sha" "$run" "$repo") > "$t/a/body/notes.md"
  }
  edit() {  # file, sed script: edit in place without `sed -i` (GNU and BSD sed disagree on its argument)
    sed "$2" "$1" > "$t/edit.tmp" && cat "$t/edit.tmp" > "$1" && rm -f "$t/edit.tmp"
  }
  want() {  # name, expected exit status
    local got; (cd "$t/repo" && check_assets "$t/a" "$tag" "$sha" "$run" "$repo") >/dev/null 2>&1 && got=0 || got=1
    if [ "$got" -ne "$2" ]; then st_fail "$1 (exit $got, want $2)"; fi
    [ "$2" -eq 0 ] || defects=$((defects + 1))
  }
  wantbody() {  # name, notes tag, expected exit status
    local got; (cd "$t/repo" && body "$2" "$sha" "$run" "$repo") >/dev/null 2>&1 && got=0 || got=1
    if [ "$got" -ne "$3" ]; then st_fail "$1 (exit $got, want $3)"; fi
    [ "$3" -eq 0 ] || defects=$((defects + 1))
  }
  mk; want "clean artifact" 0
  mk; echo x >> "$t/a/dist/statements.json"; want "asset differs from SHA256SUMS" 1
  mk; echo x >> "$t/a/dist/statements.json"; (cd "$t/a/dist" && write_sums statements.json oscint_check.py > SHA256SUMS)
  want "asset differs from the commit" 1
  mk; : > "$t/a/dist/extra.txt"; want "extra asset" 1
  mk; : > "$t/a/dist/.hidden"; want "extra hidden asset" 1
  mk; mkdir "$t/a/dist/sub"; want "extra directory" 1
  mk; rm "$t/a/dist/oscint_check.py"; want "missing asset" 1
  mk; mv "$t/a/dist/oscint_check.py" "$t/a/dist/SHA256SUMS oscint_check.py"; rm "$t/a/dist/SHA256SUMS"
  want "two asset names joined by a space in one file name" 1
  mk; : > "$t/a/dist/x${NL}y"; want "asset name with a newline" 1
  mk; edit "$t/a/dist/SHA256SUMS" '/oscint_check.py/d'; want "SHA256SUMS lists one file" 1
  mk; edit "$t/a/dist/SHA256SUMS" "s/\$/$CR/"; want "SHA256SUMS with CRLF line endings" 1
  mk; echo >> "$t/a/dist/SHA256SUMS"; want "SHA256SUMS with a blank line" 1
  mk; edit "$t/a/dist/SHA256SUMS" 's/  / /'; want "SHA256SUMS with one space" 1
  mk; edit "$t/a/body/notes.md" 's/None\./Nothing./'; want "body edited" 1
  mk; edit "$t/a/body/notes.md" "s/run $run/run 124/"; want "body names another run" 1
  mk; rm "$t/a/body/notes.md"; want "no body" 1
  wantbody "notes without '## Publishing'" v9.9.8 1
  wantbody "notes without statement changes" v9.9.7 1
  wantbody "no notes for the tag" v9.9.6 1
  (cd "$t/repo" && body "$tag" "$sha" "$run" "$repo") | grep -q '^Status' \
    && st_fail "the status line reached the body"

  # the requirements check: with no tool at all on PATH it stops, names every tool, and has done nothing
  mkdir "$t/nopath"
  if out=$( (PATH=$t/nopath; TMPDIR=$t/nopath; require publish) 2>&1 ); then st_fail "require passed with an empty PATH"
  else
    defects=$((defects + 1))
    for self_tool in git gh awk cmp find grep mktemp rm sed sort tr wc "SHA-256 tool"; do
      case $out in *"  - $self_tool: "*|*"  - a $self_tool: "*) ;; *) st_fail "require with an empty PATH does not name $self_tool" ;; esac
    done
    case $out in *"nothing was done"*) ;; *) st_fail "require does not say that nothing was done" ;; esac
  fi
  [ -z "$(list_tree "$t/nopath")" ] || st_fail "require left files behind"
  pick_sha256 || st_fail "no SHA-256 tool after the requirements test"

  if gnu_forms; then gnu=1; fi
  st_portable "$gnu"
  if [ -z "${PUBLISH_SELF_TEST_INNER-}" ]; then st_simulated "$self"; fi

  [ "$ST_RC" -eq 0 ] || return 1
  out="$defects planted defects detected, clean artifact accepted, status line excluded; SHA-256 by $SHA256_TOOL"
  out="$out; $ST_NEG refusals of the portable pieces"
  if [ "$gnu" -eq 1 ]; then out="$out; $ST_EQ comparisons with the GNU forms agree"
  else out="$out; the GNU forms are not available here, so no comparison with them"; fi
  if [ -z "${PUBLISH_SELF_TEST_INNER-}" ]; then out="$out; passes again under $ST_SIM simulated BSD userlands"; fi
  echo "publish_release self-test: PASS ($out)"
}

usage() { awk 'NR == 1 { next } /^#/ || /^$/ { print; next } { exit }' "$0"; }

case "${1:-}" in
  --self-test) require self-test; self_test ;;
  --requirements) require publish
                  echo "publish: requirements met: bash $BASH_VERSION, git, gh with 'gh attestation verify', SHA-256 by $SHA256_TOOL, and the POSIX tools" ;;
  --body) shift; [ $# -eq 4 ] || die "usage: tools/publish_release.sh --body vX.Y.Z <commit> <run id> <owner/repo>"
          require body; body "$@" ;;
  ""|-h|--help) usage; exit 2 ;;
  *) if [ $# -lt 3 ] || [ $# -gt 4 ]; then die "usage: tools/publish_release.sh vX.Y.Z <commit> <run id> [--dry-run]"; fi
     require publish; publish "$@" ;;
esac
