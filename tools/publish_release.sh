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
#   tools/publish_release.sh --self-test     # the offline checks against planted defects (no network, no gh login)
#   tools/publish_release.sh --requirements  # check the tools below and print what is missing (no network)
# Requirements, checked before anything else is done: bash 3.2 or newer; git; gh (GitHub CLI), logged in
# (`gh auth token` answers) and with a `gh attestation verify` that has the flags --signer-workflow, --source-ref
# and --source-digest; one SHA-256 tool out of sha256sum, shasum and openssl (the first that hashes two known inputs
# correctly is used, and where a second one does, every digest is computed by both and they must agree); and the
# standard tools awk, cmp, find, grep, ls, mktemp, rm, sed, sort, tr and wc (--self-test also uses basename, cat,
# chmod, cp, cut, dirname, ln, mkdir, mkfifo, mv and uname, and does not need gh or a login: it reports them apart
# and still runs every check). Only POSIX options are used, so GNU coreutils and findutils should not be needed on
# macOS. That is not established yet: the
# self-test runs under simulated BSD tools (scripts that refuse GNU-only options), which is not macOS. Until the
# self-test has passed on a Mac, run there, from the repository root,
#   bash tools/publish_release.sh --self-test > publish-self-test.txt 2>&1; echo "exit status $?"
# and send publish-self-test.txt and the exit status line: the file ends with a summary (tool versions, the SHA-256
# tool chosen, the counts) and the line `publish-release self-test: PASS` or `publish-release self-test: FAIL`.
# The release-candidate run summary prints the exact commands. Before anything is created it checks that:
# - the run is a successful release-candidate dispatch on main for exactly <commit>, and <commit> is on origin/main;
# - the run's artifact holds exactly dist/ with the three assets and body/ with notes.md, each file a regular file
#   (no symbolic link, no second hard link, no other entry anywhere), SHA256SUMS lists exactly the other two assets
#   once each, they match it, and they equal the files of <commit>;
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

# one_line TEXT: is TEXT a single line (no newline in it)? A tool that prints two digests has not given one.
one_line() { case $1 in *"$NL"*) return 1 ;; esac; return 0; }

# sha256_with TOOL FILE: FILE's SHA-256 in lowercase hex by TOOL (sha256sum, shasum or openssl), or status 1. The file
# goes in on standard input, so no tool ever parses or escapes its name.
sha256_with() {
  local out
  case $1 in
    sha256sum) out=$({ sha256sum < "$2"; } 2>/dev/null) || return 1; one_line "$out" || return 1; out=${out%% *} ;;
    shasum) out=$({ shasum -a 256 < "$2"; } 2>/dev/null) || return 1; one_line "$out" || return 1; out=${out%% *} ;;
    openssl) out=$({ openssl dgst -sha256 < "$2"; } 2>/dev/null) || return 1; one_line "$out" || return 1; out=${out##* } ;;
    *) return 1 ;;
  esac
  # the tool's answer is not trusted for its exit status alone: exactly 64 lowercase hex digits, from one line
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

# pick_sha256: set SHA256_TOOL to the first of sha256sum, shasum, openssl that passes the known-answer test, and
# SHA256_TOOL2 to the second one that does (empty if there is none)
SHA256_TOOL=
SHA256_TOOL2=
pick_sha256() {
  local d tool
  SHA256_TOOL=; SHA256_TOOL2=
  d=$(mktemp -d "${TMPDIR:-/tmp}/publish-kat.XXXXXX" 2>/dev/null) || return 1
  for tool in sha256sum shasum openssl; do
    sha256_known "$tool" "$d" || continue
    if [ -z "$SHA256_TOOL" ]; then SHA256_TOOL=$tool; else SHA256_TOOL2=$tool; break; fi
  done
  rm -rf "$d"
  [ -n "$SHA256_TOOL" ]
}

# sha256_file FILE: FILE's SHA-256 by SHA256_TOOL; where there is a SHA256_TOOL2 it must give the same digest (a
# tool can pass the known-answer test and still be wrong elsewhere: then the two are named and nothing is returned)
sha256_file() {
  local h h2
  h=$(sha256_with "$SHA256_TOOL" "$1") || return 1
  if [ -n "$SHA256_TOOL2" ]; then
    if ! h2=$(sha256_with "$SHA256_TOOL2" "$1"); then
      echo "publish: $SHA256_TOOL2 cannot hash $(show "$1"), which $SHA256_TOOL hashed" >&2; return 1
    fi
    if [ "$h" != "$h2" ]; then
      echo "publish: $SHA256_TOOL and $SHA256_TOOL2 disagree on the SHA-256 of $(show "$1") ($h and $h2)" >&2; return 1
    fi
  fi
  printf '%s\n' "$h"
}

# write_sums FILE...: checksum lines as `sha256sum FILE...` writes them for plain names (digest, two spaces, name)
write_sums() {
  local f h
  for f in "$@"; do
    h=$(sha256_file "$f") || { echo "publish: cannot hash $f" >&2; return 1; }
    printf '%s  %s\n' "$h" "$f"
  done
}

# safe_name NAME: is NAME a plain file name: not empty, not `.`, no path separator, no `..` anywhere in it (so `..`
# and `a..b` alike: no asset has such a name), no leading dash, and only printable ASCII (so no newline, tab,
# carriage return or other control character, and no byte above 126)? Decided on the text alone; nothing on disk is
# touched.
safe_name() {
  case $1 in ''|.|-*|*/*|*..*|*[!\ -~]*) return 1 ;; esac
  return 0
}

# safe_path PATH: is PATH a relative path whose every component is a safe_name?
safe_path() {
  local rest=$1
  case $1 in ''|/*|*/|*//*) return 1 ;; esac
  while :; do
    safe_name "${rest%%/*}" || return 1
    case $rest in */*) rest=${rest#*/} ;; *) return 0 ;; esac
  done
}

# bracketed LIST: the lines of LIST, each as [line], for messages (so a name with a space reads as one name)
bracketed() {
  local line
  while IFS= read -r line; do printf '[%s] ' "$(show "$line")"; done <<<"$1"
}

# no_nul FILE: does FILE have no NUL byte? ($(()) because BSD wc pads its count)
no_nul() { [ $(($(tr -d '\000' < "$1" | wc -c))) -eq $(($(wc -c < "$1"))) ]; }

# show TEXT: TEXT with every byte that is not printable ASCII replaced by `?`, for messages
show() { printf '%s' "$1" | tr -c '[:print:]' '?'; }

# plain_file PATH: is PATH a regular file, itself not a symbolic link, with exactly one hard link? (A FIFO, a device
# and a directory are not regular files. The link count is the second field of `ls -ld`, as POSIX defines it.)
plain_file() {
  local links
  if [ -L "$1" ]; then echo "publish: $(show "$1") is a symbolic link" >&2; return 1; fi
  if [ ! -e "$1" ]; then echo "publish: $(show "$1"): no such file" >&2; return 1; fi
  if [ ! -f "$1" ]; then echo "publish: $(show "$1") is not a regular file" >&2; return 1; fi
  links=$(ls -ld "$1" | awk '{ print $2 }') || return 1
  if [ "$links" != 1 ]; then echo "publish: $(show "$1") has $(show "$links") hard links, not 1" >&2; return 1; fi
}

# verify_sums FILE [NAME...]: check the files named in the checksum list FILE, in the current directory; silent on
# success. With NAMEs, FILE must list exactly those names. It replaces `sha256sum --strict --quiet -c FILE` and fails
# wherever that fails: a line that is not a checksum line, a missing or unreadable file, a wrong digest, a list
# without any checksum line. It is stricter:
# - every line must be exactly 64 lowercase hex digits, two spaces and a name of letters, digits, `.`, `_` and `-`
#   that starts with a letter, a digit or `_` and has no `..` (the lines GNU `sha256sum NAME...` writes for such
#   names). So blank lines, CRLF line endings and comment lines (which GNU sha256sum 9 accepts even with --strict),
#   uppercase digests, the `*` binary marker, BSD-style `SHA256 (name) = …` lines, backslash-escaped names and names
#   with a directory part are refused;
# - a name listed twice, a name that is not one of the NAMEs, and a NAME that is not listed are refused;
# - a listed file must be a plain file (plain_file).
# Two passes: the first reads only FILE and judges every line as text; the second, which opens the listed files,
# runs only if the first found nothing, so no name with `..` or `/` ever reaches the file system. Every problem of
# the pass that fails is reported; status 1 if any.
verify_sums() {
  local sums=$1 line hash name got n=0 bad=0 seen=$NL expected=$NL entries=''
  shift
  for name do expected=$expected$name$NL; done
  if ! plain_file "$sums"; then echo "publish: $sums: not a usable checksum list" >&2; return 1; fi
  if ! no_nul "$sums"; then echo "publish: $sums: contains a NUL byte" >&2; return 1; fi

  # pass 1: the text of the list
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
    if [ $# -gt 0 ]; then
      case $expected in
        *"$NL$name$NL"*) ;;
        *) echo "publish: $sums: line $n: $name is not an expected name" >&2; bad=1; continue ;;
      esac
    fi
    entries="$entries$hash $name$NL"
  done < "$sums"
  if [ "$n" -eq 0 ]; then echo "publish: $sums: no checksum lines" >&2; return 1; fi
  for name do
    case $seen in *"$NL$name$NL"*) ;; *) echo "publish: $sums: does not list $name" >&2; bad=1 ;; esac
  done
  [ "$bad" -eq 0 ] || return 1

  # pass 2: the files (every name here passed the checks above)
  while IFS=' ' read -r hash name; do
    [ -n "$hash" ] || continue
    if ! plain_file "$name"; then bad=1; continue; fi
    if ! got=$(sha256_file "$name"); then echo "publish: $name: cannot be hashed" >&2; bad=1; continue; fi
    if [ "$got" != "$hash" ]; then echo "publish: $name: FAILED (SHA-256 is $got)" >&2; bad=1; fi
  done <<<"$entries"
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

# check_requirements MODE: set MISSING to one line per requirement of MODE that is not met (empty if there is none),
# and SHA256_TOOL, SHA256_TOOL2. MODE is publish, self-test or body (the release body needs git, awk and
# grep only: release-candidate.yml builds it). Nothing is written but a scratch directory for the known-answer test.
MISSING=
check_requirements() {
  local mode=$1 t tools help flag
  MISSING=
  case $mode in
    body) tools="git awk grep" ;;
    self-test) tools="git awk basename cat chmod cmp cp cut dirname find grep ln ls mkdir mkfifo mktemp mv rm sed sort tr uname wc" ;;
    *) tools="git gh awk cmp find grep ls mktemp rm sed sort tr wc" ;;
  esac
  for t in $tools; do
    command -v "$t" >/dev/null 2>&1 && continue
    case $t in
      git) MISSING="$MISSING  - git: not found (macOS: xcode-select --install, or brew install git)$NL" ;;
      gh) MISSING="$MISSING  - gh: not found (GitHub CLI; macOS: brew install gh; then gh auth login)$NL" ;;
      *) MISSING="$MISSING  - $t: not found (a standard tool; part of macOS and of every Linux base system)$NL" ;;
    esac
  done
  if command -v grep >/dev/null 2>&1 && ! printf 'v1.22.333\n' | grep -qxE 'v[0-9]+\.[0-9]+\.[0-9]{3}' 2>/dev/null; then
    MISSING="$MISSING  - grep: does not support -E with -x and {n} repetition (POSIX grep is needed)$NL"
  fi
  if command -v awk >/dev/null 2>&1 && [ "$(printf 'a b\n' | awk -v r=b '$2 == r { print $1 }' 2>/dev/null)" != a ]; then
    MISSING="$MISSING  - awk: does not run a POSIX program with -v (POSIX awk is needed)$NL"
  fi
  if [ "$mode" != body ]; then
    if ! pick_sha256; then
      MISSING="$MISSING  - a SHA-256 tool: none of sha256sum, shasum -a 256 and openssl dgst -sha256 gives the right digest of a known input (shasum ships with macOS; or brew install openssl) [mktemp -d must work too]$NL"
    fi
  fi
  if [ "$mode" = publish ] && command -v gh >/dev/null 2>&1; then
    # both questions are answered on this machine, without the network: the help text, and the stored login
    help=$(GH_NO_UPDATE_NOTIFIER=1 gh attestation verify --help 2>/dev/null) || help=
    if [ -z "$help" ]; then
      MISSING="$MISSING  - gh: has no 'gh attestation verify' (a newer GitHub CLI is needed; macOS: brew upgrade gh)$NL"
    else
      for flag in --signer-workflow --source-ref --source-digest; do
        case $help in
          *"$flag"*) ;;
          *) MISSING="$MISSING  - gh: 'gh attestation verify' has no $flag flag (a newer GitHub CLI is needed; macOS: brew upgrade gh)$NL" ;;
        esac
      done
    fi
    if ! GH_NO_UPDATE_NOTIFIER=1 gh auth token >/dev/null 2>&1; then
      MISSING="$MISSING  - gh: not logged in ('gh auth token' gives no token; run: gh auth login)$NL"
    fi
  fi
}

# require MODE: stop, before anything else is done, unless every requirement of MODE is met
require() {
  check_requirements "$1"
  if [ -n "$MISSING" ]; then
    printf 'publish: STOP: requirements not met; nothing was done:\n%s' "$MISSING" >&2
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

# check_assets DIR TAG COMMIT RUN REPO: DIR is the downloaded artifact; COMMIT is in this clone. The artifact that
# release-candidate.yml uploads (paths `dist` and `body`) holds dist/ with the three assets and body/notes.md, and
# nothing else: exactly that is accepted.
check_assets() {
  local dir=$1 tag=$2 sha=$3 run=$4 repo=$5 got want expect name
  if [ ! -d "$dir/dist" ] || [ ! -f "$dir/body/notes.md" ]; then die "$dir has no dist/ or body/notes.md"; fi
  if [ -L "$dir/dist" ]; then die "dist/ in $dir is a symbolic link"; fi
  if [ -L "$dir/body" ]; then die "body/ in $dir is a symbolic link"; fi
  # every entry of the artifact, at any depth, without following links: every name must be safe, and the entries
  # must be exactly the expected ones (compared as lists of lines, so a name with a space cannot stand for two)
  got=$(list_tree "$dir") || die "cannot list the artifact in $dir"
  while IFS= read -r name; do
    [ -z "$name" ] || safe_path "$name" || die "the artifact has an entry with an unsafe name: [$(show "$name")]"
  done <<<"$got"
  want=$({ printf 'body\nbody/notes.md\ndist\n'; printf 'dist/%s\n' "${ASSETS[@]}"; } | LC_ALL=C sort)
  [ "$got" = "$want" ] || die "the artifact holds $(bracketed "$got"), not exactly $(bracketed "$want")"
  plain_file "$dir/body/notes.md" || die "body/notes.md in $dir is not a plain file (a regular file, no link)"
  for name in "${ASSETS[@]}"; do
    plain_file "$dir/dist/$name" || die "the asset $name is not a plain file (a regular file, no link)"
  done
  no_nul "$dir/dist/SHA256SUMS" || die "SHA256SUMS contains a NUL byte"
  [ "$(awk '{print $2}' "$dir/dist/SHA256SUMS" | LC_ALL=C sort | tr '\n' ' ')" = "oscint_check.py statements.json " ] \
    || die "SHA256SUMS does not list exactly oscint_check.py and statements.json"
  (cd "$dir/dist" && verify_sums SHA256SUMS oscint_check.py statements.json) || die "an asset does not match SHA256SUMS"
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
ST_DONE=1   # empty while a self-test runs
# st_exit: the EXIT trap of a self-test. Whatever stopped the run early (a failing command under `set -e`, a missing
# tool, a signal), the output still ends with the FAIL line and the status is not 0.
st_exit() {
  local rc=$?
  [ -z "$ST_DIR" ] || rm -rf "$ST_DIR"
  if [ -z "$ST_DONE" ]; then
    echo "publish-release self-test: stopped before its end (exit status $rc)"
    echo "publish-release self-test: FAIL"
    [ "$rc" -ne 0 ] || exit 1
  fi
}
st_fail() { echo "publish-release self-test: FAIL: $*"; ST_RC=1; }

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
  local gnu=$1 d=$ST_DIR/p tool h ref name rc_new rc_gnu err case_name expect agree real field out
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
  VNAMES=
  vcase() {
    case_name=$1; expect=$2; agree=$3
    # shellcheck disable=SC2086  # VNAMES is a list of plain names
    rc_new=0; err=$(cd "$d/sums" && verify_sums ../S $VNAMES 2>&1) || rc_new=1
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
  printf '%s  ..\n' "$h" > "$d/S"; vcase "the name .." 1 any "'..'"
  cp "$d/sums/a.txt" "$d/sums/a..b"; printf '%s  a..b\n' "$h" > "$d/S"; vcase "the name a..b (an existing file, right digest)" 1 stricter "'..'"
  printf '%s  a\303\251.txt\n' "$h" > "$d/S"; vcase "name with a non-ASCII byte" 1 any 'improperly formatted'
  printf '%s\303\251  a.txt\n' "$(printf '%s' "$h" | cut -c1-62)" > "$d/S"; vcase "digest field of 64 bytes with a non-ASCII character" 1 any 'improperly formatted (digest)'
  { cat "$d/good"; printf '%s  ./a.txt\n' "$h"; } > "$d/S"; vcase "path with a directory part" 1 stricter 'directory part'
  { cat "$d/good"; printf '%s  a.txt\n' "$h"; } > "$d/S"; vcase "duplicate entry" 1 stricter 'listed twice'
  tr 'a-f' 'A-F' < "$d/good" | sed 's/A\.txt/a.txt/; s/B_2/b_2/' > "$d/S"; vcase "uppercase digest" 1 stricter 'improperly formatted'
  sed 's/  / */' "$d/good" > "$d/S"; vcase "binary marker" 1 stricter 'improperly formatted'
  { printf '# comment\n'; cat "$d/good"; } > "$d/S"; vcase "comment line" 1 stricter 'improperly formatted'
  printf 'SHA256 (a.txt) = %s\n' "$h" > "$d/S"; vcase "BSD-style line" 1 stricter 'improperly formatted'
  printf 'd\n' > "$d/sums/-n"; printf '%s  -n\n' "$(sha256_file "$d/sums/-n")" > "$d/S"; vcase "name with a leading dash" 1 stricter 'improperly formatted'
  printf 'e\n' > "$d/sums/a b"; printf '%s  a b\n' "$(sha256_file "$d/sums/a b")" > "$d/S"; vcase "name with a space" 1 stricter 'improperly formatted'
  printf '%s  a.txt\n\000' "$h" > "$d/S"; vcase "NUL byte" 1 any 'NUL'
  #    traversal is refused on the text, before any file is looked at: the missing file of line 1 is not reported
  { printf '%s  c.txt\n' "$h"; printf '%s  ../outside\n' "$ref"; } > "$d/S"; vcase "path with .. after a missing file" 1 any "'..'"
  case $err in *"no such file"*) st_fail "verify_sums looked at the files before refusing a name with '..'" ;; esac
  #    file types
  printf 'l\n' > "$d/target"; ln -s ../target "$d/sums/link.txt"
  printf '%s  link.txt\n' "$(sha256_file "$d/target")" > "$d/S"; vcase "listed file is a symbolic link" 1 stricter 'symbolic link'
  printf 'k\n' > "$d/sums/hard1"; ln "$d/sums/hard1" "$d/sums/hard2"
  printf '%s  hard1\n' "$(sha256_file "$d/sums/hard1")" > "$d/S"; vcase "listed file has a second hard link" 1 stricter 'hard links'
  mkdir "$d/sums/dir.d"; printf '%s  dir.d\n' "$h" > "$d/S"; vcase "listed file is a directory" 1 same 'not a regular file'
  mkfifo "$d/sums/fifo"; printf '%s  fifo\n' "$h" > "$d/S"; rc_new=0
  err=$(cd "$d/sums" && verify_sums ../S 2>&1) || rc_new=1   # not vcase: GNU sha256sum would wait on the FIFO
  ST_NEG=$((ST_NEG + 1)); case $rc_new$err in 1*"not a regular file"*) ;; *) st_fail "verify_sums: listed file is a FIFO: exit $rc_new, '$err'" ;; esac
  #    the expected names
  VNAMES="a.txt b_2.json"
  cp "$d/good" "$d/S"; vcase "exactly the expected names" 0 same ''
  { sed 1d "$d/good"; sed -n 1p "$d/good"; } > "$d/S"; vcase "exactly the expected names, other order" 0 same ''
  sed 1d "$d/good" > "$d/S"; vcase "an expected name is not listed" 1 stricter 'does not list a.txt'
  printf 'o\n' > "$d/sums/other"; { cat "$d/good"; printf '%s  other\n' "$(sha256_file "$d/sums/other")"; } > "$d/S"
  vcase "line for a name that is not expected" 1 stricter 'other is not an expected name'
  { cat "$d/good"; sed -n 2p "$d/good"; } > "$d/S"; vcase "duplicate entry, expected names" 1 stricter 'listed twice'
  VNAMES=
  ln -s good "$d/S2"; rm -f "$d/S"; mv "$d/S2" "$d/S"; vcase "the list is a symbolic link" 1 stricter 'symbolic link'
  rm -f "$d/S"; vcase "no list" 1 same 'no such file'

  # 5. names
  for name in a.txt SHA256SUMS "a b" "a.b-c_d"; do safe_name "$name" || st_fail "safe_name refuses '$name'"; done
  for name in '' . .. -x a/b /a a..b ..a a.. ../a "a${NL}b" "a$(printf '\t')b" "a${CR}" "$(printf 'a\177')" "$(printf '\001')" \
      "$(printf 'a\303\251')" "$(printf 'a\302\205b')" "$(printf '\377')"; do
    if safe_name "$name"; then st_fail "safe_name accepts '$(show "$name")'"; else ST_NEG=$((ST_NEG + 1)); fi
  done
  for name in a dist/a.txt "a b/c" a/b/c; do safe_path "$name" || st_fail "safe_path refuses '$name'"; done
  for name in '' / /a a/ a//b ../a a/../b a/..b/c a/-b a/. "a/b${NL}c"; do
    if safe_path "$name"; then st_fail "safe_path accepts '$(show "$name")'"; else ST_NEG=$((ST_NEG + 1)); fi
  done
  [ "$(bracketed "a b${NL}c")" = '[a b] [c] ' ] || st_fail "bracketed does not show each line in brackets"

  # 6. the locale: patterns, ranges and lengths are byte-wise (LC_ALL=C), whatever the caller's locale is. In a
  #    UTF-8 locale the two bytes of U+00E9 count as one character, and old bashes match uppercase letters with [a-f].
  name=$(printf '\303\251')
  [ "$LC_ALL" = C ] || st_fail "LC_ALL is '$LC_ALL', not C"
  [ "${#name}" -eq 2 ] || st_fail "the length of a two-byte character is ${#name}, not 2: patterns are not byte-wise"
  case B in [a-f]) st_fail "the range [a-f] matches an uppercase letter" ;; esac

  # 7. a hashing tool is not believed for its exit status: the same tool name, exiting 0, with other output
  fake() {  # the output a fake sha256sum prints (with printf); then: does sha256_with accept it?
    mkdir -p "$d/fake"; printf '#!/bin/sh\nprintf %s\n' "'$1'" > "$d/fake/sha256sum"; chmod +x "$d/fake/sha256sum"
    (PATH="$d/fake:$PATH"; sha256_with sha256sum "$d/empty-file") 2>/dev/null
  }
  : > "$d/empty-file"; h=e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855
  [ "$(fake "$h  -\\n")" = "$h" ] || st_fail "sha256_with refuses a fake tool that prints one well-formed line"
  for out in "not a digest  -\\n" "$(printf '%s' "$h" | tr 'a-f' 'A-F')  -\\n" "$h  -\\n$h  -\\n" \
      "$h\\n$h\\n" "$(printf '%s' "$h" | cut -c1-63)  -\\n" "${h}0  -\\n" "" "\\n$h  -\\n"; do
    if fake "$out" >/dev/null; then st_fail "sha256_with accepts a tool that exits 0 and prints '$out'"
    else ST_NEG=$((ST_NEG + 1)); fi
  done
  #    a tool that passes the known-answer test and is wrong elsewhere comes first: it is contradicted by the second
  #    tool, and the two are named (alone it would have been believed: its digest of a.txt is the one listed)
  case $SHA256_TOOL in
    sha256sum) real=$(command -v sha256sum); field='$1' ;;
    shasum) real="$(command -v shasum) -a 256"; field='$1' ;;
    *) real="$(command -v openssl) dgst -sha256"; field='$NF' ;;
  esac
  printf '#!/bin/sh\nd=$(%s | awk %s)\ncase $d in e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855|ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad) echo "$d  -" ;; *) echo "%s  -" ;; esac\n' \
    "$real" "'{ print $field }'" "$(printf '%064d' 0)" > "$d/fake/sha256sum"
  printf '%s  a.txt\n' "$(printf '%064d' 0)" > "$d/S"
  rc_new=0; err=$( (PATH="$d/fake:$PATH"; pick_sha256 && echo "tools: $SHA256_TOOL, $SHA256_TOOL2" && cd "$d/sums" && verify_sums ../S) 2>&1) || rc_new=1
  case $err in
    "tools: sha256sum, "?*) case $rc_new$err in 1*"disagree on the SHA-256"*) ST_NEG=$((ST_NEG + 1)) ;; *) st_fail "a lying first hashing tool is not contradicted by the second: exit $rc_new, '$err'" ;; esac ;;
    "tools: sha256sum, ") echo "publish-release self-test: note: only one working SHA-256 tool here; the cross-check of two tools was not tested" ;;
    *) st_fail "the fake sha256sum that passes the known-answer test was not chosen first: '$err'" ;;
  esac
  rm -rf "$d/fake"

  # 8. the requirements for publishing, with stand-ins for gh: each answers `attestation verify --help` and
  #    `auth token` in its own way, and nothing else
  ghcase() {  # name, help text ('' = no such subcommand), status of `auth token`, text MISSING must contain ('' = no gh line)
    mkdir -p "$d/gh"
    printf '#!/bin/sh\ncase "$1 $2" in\n"attestation verify") %s ;;\n"auth token") exit %s ;;\nesac\nexit 1\n' \
      "$(if [ -n "$2" ]; then printf "echo '%s'; exit 0" "$2"; else printf 'echo "unknown command" >&2; exit 1'; fi)" "$3" > "$d/gh/gh"
    chmod +x "$d/gh/gh"
    out=$( (PATH="$d/gh:$PATH"; check_requirements publish; printf '%s' "$MISSING") 2>&1) || true
    if [ -n "$4" ]; then
      ST_NEG=$((ST_NEG + 1)); case $out in *"  - gh: "*"$4"*) ;; *) st_fail "requirements, $1: '$out' does not say '$4'" ;; esac
    else case $out in *"  - gh: "*) st_fail "requirements, $1: a complete gh is refused: '$out'" ;; esac
    fi
  }
  ghcase "a complete gh" 'FLAGS --signer-workflow string --source-ref string --source-digest string' 0 ''
  ghcase "gh without attestation verify" '' 0 "has no 'gh attestation verify'"
  ghcase "gh without --signer-workflow" 'FLAGS --source-ref string --source-digest string' 0 'no --signer-workflow flag'
  ghcase "gh without --source-ref" 'FLAGS --signer-workflow string --source-digest string' 0 'no --source-ref flag'
  ghcase "gh without --source-digest" 'FLAGS --signer-workflow string --source-ref string' 0 'no --source-digest flag'
  ghcase "gh not logged in" 'FLAGS --signer-workflow string --source-ref string --source-digest string' 1 'not logged in'
  rm -rf "$d/gh"; pick_sha256 || st_fail "no SHA-256 tool after the requirements cases"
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
      echo "publish-release self-test: note: no $want here; the simulated userland '$mode' was not run"; continue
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
      *"  SHA-256 tool: $want;"*"publish-release self-test: PASS") ST_SIM=$((ST_SIM + 1)) ;;
      *) st_fail "simulated userland $mode: expected a PASS with the SHA-256 tool $want, got: $out" ;;
    esac
  done
}

self_test() {
  local t sha tag=v9.9.9 run=123 repo=o/r self self_tool gnu=0 out defects=0 hostile_rc
  # GNU sha256sum of the two files this test commits: '{"statements": []}\n' and 'print("check")\n'
  local fx_statements=c00b8f182414251ee9e45e3e95db53b3088a6c59b821a0de167057c75852dc6e
  local fx_check=0a0960d71e091d19f946cd0a14a923f520768166146384ab4279a28e001860eb
  self=$(cd "$(dirname "$0")" && pwd)/$(basename "$0")
  ST_RC=0; ST_EQ=0; ST_NEG=0; ST_SIM=0
  t=$(mktemp -d "${TMPDIR:-/tmp}/publish-self-test.XXXXXX"); ST_DIR=$t
  # git as this test needs it, whatever the user's and the system's configuration say (signing, hooks, identity,
  # templates): none of it is read, and what would break the test's commit is switched off by name as well, for a
  # git that does not know GIT_CONFIG_GLOBAL (before 2.32)
  unset GIT_DIR GIT_WORK_TREE GIT_INDEX_FILE GIT_OBJECT_DIRECTORY GIT_NAMESPACE GIT_CONFIG GIT_CONFIG_COUNT \
    GIT_CONFIG_PARAMETERS GIT_TEMPLATE_DIR
  GIT_CONFIG_GLOBAL=/dev/null; GIT_CONFIG_SYSTEM=/dev/null; GIT_CONFIG_NOSYSTEM=1; GIT_TERMINAL_PROMPT=0
  GIT_AUTHOR_NAME=self-test; GIT_AUTHOR_EMAIL=self-test@example.invalid
  GIT_COMMITTER_NAME=self-test; GIT_COMMITTER_EMAIL=self-test@example.invalid
  export GIT_CONFIG_GLOBAL GIT_CONFIG_SYSTEM GIT_CONFIG_NOSYSTEM GIT_TERMINAL_PROMPT
  export GIT_AUTHOR_NAME GIT_AUTHOR_EMAIL GIT_COMMITTER_NAME GIT_COMMITTER_EMAIL
  git -C "$t" init -q repo
  mkdir -p "$t/repo/stamps" "$t/repo/tools" "$t/repo/docs/release-notes"
  echo '{"statements": []}' > "$t/repo/stamps/statements.json"; echo 'print("check")' > "$t/repo/tools/oscint_check.py"
  printf '# notes\n\nStatus: prepared.\n\nA minor release. Text.\n\n## Statement changes\n\nNone.\n\n## Publishing\n\nSteps.\n' \
    > "$t/repo/docs/release-notes/$tag.md"
  printf '# notes\n\nA minor release. Text.\n\n## Statement changes\n\nNone.\n' > "$t/repo/docs/release-notes/v9.9.8.md"
  printf '# notes\n\nA minor release. Text.\n\n## Evidence\n\n## Publishing\n' > "$t/repo/docs/release-notes/v9.9.7.md"
  git -C "$t/repo" add -A
  git -C "$t/repo" -c commit.gpgsign=false -c core.hooksPath=/dev/null commit -q -m t
  sha=$(git -C "$t/repo" rev-parse HEAD)
  mk() {
    rm -rf "$t/a" "$t/aux"; mkdir -p "$t/a/dist" "$t/a/body" "$t/aux"   # aux: for what a test puts outside the artifact
    cp "$t/repo/stamps/statements.json" "$t/repo/tools/oscint_check.py" "$t/a/dist/"
    (cd "$t/a/dist" && write_sums statements.json oscint_check.py > SHA256SUMS)
    (cd "$t/repo" && body "$tag" "$sha" "$run" "$repo") > "$t/a/body/notes.md"
  }
  edit() {  # file, sed script: edit in place without `sed -i` (GNU and BSD sed disagree on its argument)
    sed "$2" "$1" > "$t/edit.tmp" && cat "$t/edit.tmp" > "$1" && rm -f "$t/edit.tmp"
  }
  want() {  # name, expected exit status, [text the messages must contain]
    local got=0 msg
    msg=$( (cd "$t/repo" && check_assets "$t/a" "$tag" "$sha" "$run" "$repo") 2>&1 >/dev/null) || got=1
    if [ "$got" -ne "$2" ]; then st_fail "$1 (exit $got, want $2): $msg"; fi
    [ "$2" -eq 0 ] || defects=$((defects + 1))
    case $msg in *"${3-}"*) ;; *) st_fail "$1: the message '$msg' does not say '$3'" ;; esac
  }
  wantbody() {  # name, notes tag, expected exit status
    local got; (cd "$t/repo" && body "$2" "$sha" "$run" "$repo") >/dev/null 2>&1 && got=0 || got=1
    if [ "$got" -ne "$3" ]; then st_fail "$1 (exit $got, want $3)"; fi
    [ "$3" -eq 0 ] || defects=$((defects + 1))
  }
  if gnu_forms; then gnu=1; fi
  mk; want "clean artifact" 0
  # SHA256SUMS exactly as release-candidate.yml writes it (GNU `sha256sum statements.json oscint_check.py`: digest,
  # two spaces, name, newline), and in the other order: first a literal copy of GNU's output for the two files of
  # this test, so that it is checked on machines without GNU sha256sum too, then GNU sha256sum itself where it exists
  mk; printf '%s  statements.json\n%s  oscint_check.py\n' "$fx_statements" "$fx_check" > "$t/a/dist/SHA256SUMS"
  want "SHA256SUMS as GNU sha256sum writes it (literal)" 0
  mk; printf '%s  oscint_check.py\n%s  statements.json\n' "$fx_check" "$fx_statements" > "$t/a/dist/SHA256SUMS"
  want "SHA256SUMS as GNU sha256sum writes it (literal), other order" 0
  if [ "$gnu" -eq 1 ]; then
    mk; (cd "$t/a/dist" && sha256sum statements.json oscint_check.py > SHA256SUMS)
    printf '%s  statements.json\n%s  oscint_check.py\n' "$fx_statements" "$fx_check" | cmp -s - "$t/a/dist/SHA256SUMS" \
      || st_fail "the literal SHA256SUMS of this test is not what GNU sha256sum writes"
    want "SHA256SUMS written by GNU sha256sum" 0; ST_EQ=$((ST_EQ + 1))
    mk; (cd "$t/a/dist" && sha256sum oscint_check.py statements.json > SHA256SUMS)
    want "SHA256SUMS written by GNU sha256sum, other order" 0; ST_EQ=$((ST_EQ + 1))
  fi
  mk; echo x >> "$t/a/dist/statements.json"; want "asset differs from SHA256SUMS" 1
  mk; echo x >> "$t/a/dist/statements.json"; (cd "$t/a/dist" && write_sums statements.json oscint_check.py > SHA256SUMS)
  want "statements.json differs from the commit, SHA256SUMS agrees with it" 1 'statements.json is not stamps/statements.json of'
  mk; echo x >> "$t/a/dist/oscint_check.py"; (cd "$t/a/dist" && write_sums statements.json oscint_check.py > SHA256SUMS)
  want "oscint_check.py differs from the commit, SHA256SUMS agrees with it" 1 'oscint_check.py is not tools/oscint_check.py of'
  # the entries of the artifact
  mk; : > "$t/a/extra"; want "extra file at the top of the artifact" 1 'not exactly'
  mk; mkdir "$t/a/extra"; want "extra directory at the top of the artifact" 1 'not exactly'
  mk; : > "$t/a/.hidden"; want "hidden file at the top of the artifact" 1 'not exactly'
  mk; ln -s dist "$t/a/dist2"; want "extra symbolic link at the top of the artifact" 1 'not exactly'
  mk; : > "$t/a/body/other.md"; want "extra file in body/" 1 'not exactly'
  mk; mkdir "$t/a/body/sub"; want "extra directory in body/" 1 'not exactly'
  mk; : > "$t/a/body/-x"; want "unsafe name in body/" 1 'unsafe name'
  mk; : > "$t/a/dist/extra.txt"; want "extra asset" 1 'not exactly'
  mk; : > "$t/a/dist/.hidden"; want "extra hidden asset" 1 'not exactly'
  mk; mkdir "$t/a/dist/sub"; want "extra directory" 1 'not exactly'
  mk; rm "$t/a/dist/oscint_check.py"; want "missing asset" 1 'not exactly'
  mk; mv "$t/a/dist/oscint_check.py" "$t/a/dist/SHA256SUMS oscint_check.py"; rm "$t/a/dist/SHA256SUMS"
  want "two asset names joined by a space in one file name" 1 '[dist/SHA256SUMS oscint_check.py] [dist/statements.json] , not exactly'
  # unsafe names
  mk; : > "$t/a/dist/x${NL}y"; want "entry name with a newline" 1 'newline'
  mk; : > "$t/a/dist/a..b"; want "entry name with .." 1 'unsafe name'
  mk; : > "$t/a/dist/-x"; want "entry name with a leading dash" 1 'unsafe name'
  mk; : > "$t/a/dist/a$(printf '\t')b"; want "entry name with a control character" 1 'unsafe name'
  mk; mkdir "$t/a/dist/sub"; : > "$t/a/dist/sub/statements.json"; want "entry in a subdirectory" 1 'not exactly'
  # file types
  mk; mv "$t/a/dist/statements.json" "$t/aux/elsewhere.json"; ln -s ../../aux/elsewhere.json "$t/a/dist/statements.json"
  want "asset is a symbolic link to a file with the right content" 1 'the asset statements.json is not a plain file'
  mk; mv "$t/a/dist/SHA256SUMS" "$t/aux/sums"; ln -s ../../aux/sums "$t/a/dist/SHA256SUMS"
  want "SHA256SUMS is a symbolic link" 1 'the asset SHA256SUMS is not a plain file'
  mk; mv "$t/a/dist" "$t/a/realdist"; ln -s realdist "$t/a/dist"; want "dist/ is a symbolic link" 1 'dist/ in'
  mk; mv "$t/a/body" "$t/a/realbody"; ln -s realbody "$t/a/body"; want "body/ is a symbolic link" 1 'body/ in'
  mk; mv "$t/a/body/notes.md" "$t/aux/notes"; ln -s ../../aux/notes "$t/a/body/notes.md"; want "the body is a symbolic link" 1 'body/notes.md in'
  mk; rm "$t/a/dist/oscint_check.py"; mkdir "$t/a/dist/oscint_check.py"; want "asset replaced by a directory" 1 'the asset oscint_check.py is not a plain file'
  mk; rm "$t/a/dist/oscint_check.py"; mkfifo "$t/a/dist/oscint_check.py"; want "asset replaced by a FIFO" 1 'the asset oscint_check.py is not a plain file'
  mk; ln "$t/a/dist/statements.json" "$t/aux/second-link"; want "asset with a second hard link" 1 'the asset statements.json is not a plain file'
  # SHA256SUMS
  mk; edit "$t/a/dist/SHA256SUMS" '/oscint_check.py/d'; want "SHA256SUMS lists one file" 1 'does not list exactly'
  mk; sed -n 1p "$t/a/dist/SHA256SUMS" >> "$t/a/dist/SHA256SUMS"; want "SHA256SUMS with a duplicate line" 1 'does not list exactly'
  mk; printf '%s  SHA256SUMS\n' "$fx_check" >> "$t/a/dist/SHA256SUMS"; want "SHA256SUMS with a line for a third name" 1 'does not list exactly'
  mk; printf '%s  ../../aux/elsewhere\n' "$fx_check" >> "$t/a/dist/SHA256SUMS"; cp "$t/a/dist/oscint_check.py" "$t/aux/elsewhere"
  want "SHA256SUMS with a line for a name with .." 1 'does not list exactly'
  mk; edit "$t/a/dist/SHA256SUMS" 's|  statements|  ./statements|'; want "SHA256SUMS with a name with a directory part" 1 'does not list exactly'
  mk; edit "$t/a/dist/SHA256SUMS" '1s/$/ x/'; want "SHA256SUMS with text after a name" 1 'improperly formatted'
  mk; edit "$t/a/dist/SHA256SUMS" "s/\$/$CR/"; want "SHA256SUMS with CRLF line endings" 1 'does not list exactly'
  mk; echo >> "$t/a/dist/SHA256SUMS"; want "SHA256SUMS with a blank line" 1 'does not list exactly'
  mk; edit "$t/a/dist/SHA256SUMS" 's/  / /'; want "SHA256SUMS with one space" 1 'improperly formatted'
  mk; edit "$t/a/dist/SHA256SUMS" 's/  / */'; want "SHA256SUMS with the binary marker" 1 'does not list exactly'
  mk; printf '\000' >> "$t/a/dist/SHA256SUMS"; want "SHA256SUMS with a NUL byte" 1 'NUL'
  mk; edit "$t/a/body/notes.md" 's/None\./Nothing./'; want "body edited" 1
  mk; edit "$t/a/body/notes.md" "s/run $run/run 124/"; want "body names another run" 1
  mk; rm "$t/a/body/notes.md"; want "no body" 1 'has no dist/ or body/notes.md'
  mk; rm "$t/a/body/notes.md"; mkdir "$t/a/body/notes.md"; want "the body is a directory" 1 'has no dist/ or body/notes.md'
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
    for self_tool in git gh awk cmp find grep ls mktemp rm sed sort tr wc "SHA-256 tool"; do
      case $out in *"  - $self_tool: "*|*"  - a $self_tool: "*) ;; *) st_fail "require with an empty PATH does not name $self_tool" ;; esac
    done
    case $out in *"nothing was done"*) ;; *) st_fail "require does not say that nothing was done" ;; esac
  fi
  [ -z "$(list_tree "$t/nopath")" ] || st_fail "require left files behind"
  pick_sha256 || st_fail "no SHA-256 tool after the requirements test"

  st_portable "$gnu"
  if [ -z "${PUBLISH_SELF_TEST_INNER-}" ]; then
    st_simulated "$self"
    # a user's git configuration that breaks every plain commit (signing with a program that does not exist, a
    # failing pre-commit hook), as global configuration and as ~/.gitconfig: the self-test passes all the same
    mkdir -p "$t/hostile/hooks" "$t/hostile/scratch"
    printf '#!/bin/sh\nexit 1\n' > "$t/hostile/hooks/pre-commit"; chmod +x "$t/hostile/hooks/pre-commit"
    printf '[commit]\n\tgpgsign = true\n[gpg]\n\tprogram = %s\n[core]\n\thooksPath = %s\n' \
      "$t/hostile/no-such-gpg" "$t/hostile/hooks" > "$t/hostile/.gitconfig"
    git -C "$t/hostile" init -q scratch
    if (GIT_CONFIG_GLOBAL=$t/hostile/.gitconfig; HOME=$t/hostile; export HOME
        git -C "$t/hostile/scratch" commit -q --allow-empty -m x) >/dev/null 2>&1; then
      st_fail "the hostile git configuration does not break a plain commit, so its test proves nothing"
    fi
    hostile_rc=0
    out=$(GIT_CONFIG_GLOBAL=$t/hostile/.gitconfig HOME=$t/hostile XDG_CONFIG_HOME=$t/hostile/.config \
          PUBLISH_SELF_TEST_INNER=1 "$BASH" "$self" --self-test 2>&1) || hostile_rc=$?
    case $hostile_rc${out##*"$NL"} in
      "0publish-release self-test: PASS") defects=$((defects + 1)) ;;
      *) st_fail "under a hostile git configuration the self-test exits $hostile_rc: $out" ;;
    esac
    # a run that cannot even start (no tool on PATH) still ends with the FAIL line
    hostile_rc=0; out=$(PATH=$t/nopath "$BASH" "$self" --self-test 2>&1) || hostile_rc=$?
    case $hostile_rc${out##*"$NL"} in
      0*) st_fail "a self-test without any tool exits 0" ;;
      *"publish-release self-test: FAIL") defects=$((defects + 1)) ;;
      *) st_fail "a self-test without any tool does not end with the FAIL line: $out" ;;
    esac
  fi

  # the summary: the same lines on every machine, to be compared
  echo "publish-release self-test: summary"
  echo "  system: $(uname -sr 2>/dev/null || echo unknown)$(command -v sw_vers >/dev/null 2>&1 && printf ', macOS %s' "$(sw_vers -productVersion 2>/dev/null)")"
  echo "  bash: $BASH_VERSION"
  for self_tool in git find sed awk sort grep; do echo "  $self_tool: $(tool_version "$self_tool")"; done
  echo "  SHA-256 tool: $SHA256_TOOL; cross-checked with: ${SHA256_TOOL2:-none} (passing the known-answer test:$(passing_sha256))"
  echo "  planted defects detected: $defects; clean artifacts accepted; status line excluded"
  echo "  refusals of the portable pieces: $ST_NEG"
  if [ "$gnu" -eq 1 ]; then echo "  comparisons with the GNU forms: $ST_EQ agree"
  else echo "  comparisons with the GNU forms: none (GNU find -printf and sha256sum --strict are not available here)"; fi
  if [ -z "${PUBLISH_SELF_TEST_INNER-}" ]; then
    echo "  simulated BSD userlands passed: $ST_SIM of 3 (scripts that refuse GNU-only options; not a test on macOS)"
  fi
  check_requirements publish
  if [ -z "$MISSING" ]; then echo "  requirements for publishing: met (gh: $(tool_version gh))"
  else printf '  requirements for publishing: NOT MET (the checks above do not need them):\n%s' "$MISSING" | sed 's/^  - /    - /'; fi
  pick_sha256 || st_fail "no SHA-256 tool at the end"
  ST_DONE=1
  if [ "$ST_RC" -ne 0 ]; then echo "publish-release self-test: FAIL"; return 1; fi
  echo "publish-release self-test: PASS"
}

# tool_version TOOL: the first line of `TOOL --version`, or a note (the BSD tools of macOS mostly have no --version)
tool_version() {
  local v
  command -v "$1" >/dev/null 2>&1 || { printf 'not found'; return 0; }
  v=$({ "$1" --version < /dev/null; } 2>/dev/null | sed -n 1p) || v=
  [ -n "$v" ] || v="no --version (not GNU)"
  show "$v"
}

# passing_sha256: the SHA-256 tools that pass the known-answer test here, each after a space
passing_sha256() {
  local tool d=$ST_DIR/kat
  mkdir -p "$d"
  for tool in sha256sum shasum openssl; do if sha256_known "$tool" "$d"; then printf ' %s' "$tool"; fi; done
}

usage() { awk 'NR == 1 { next } /^#/ || /^$/ { print; next } { exit }' "$0"; }

case "${1:-}" in
  --self-test) [ $# -eq 1 ] || die "usage: tools/publish_release.sh --self-test"
               ST_DONE=; trap st_exit EXIT; trap 'exit 130' INT; trap 'exit 143' TERM
               require self-test; self_test ;;
  --requirements) [ $# -eq 1 ] || die "usage: tools/publish_release.sh --requirements"
                  require publish
                  echo "publish: requirements met: bash $BASH_VERSION; git; gh, logged in, with 'gh attestation verify' and its flags --signer-workflow, --source-ref and --source-digest; SHA-256 by $SHA256_TOOL${SHA256_TOOL2:+, cross-checked with $SHA256_TOOL2}; the standard tools" ;;
  --body) shift; [ $# -eq 4 ] || die "usage: tools/publish_release.sh --body vX.Y.Z <commit> <run id> <owner/repo>"
          require body; body "$@" ;;
  ""|-h|--help) usage; exit 2 ;;
  *) if [ $# -lt 3 ] || [ $# -gt 4 ]; then die "usage: tools/publish_release.sh vX.Y.Z <commit> <run id> [--dry-run]"; fi
     # the arguments first (the same four checks as at the top of publish), so that a malformed one is reported as
     # such and not as a missing tool
     echo "$1" | grep -qxE 'v[0-9]+\.[0-9]+\.[0-9]+' || die "'$1' is not vX.Y.Z"
     echo "$2" | grep -qxE '[0-9a-f]{40}' || die "'$2' is not a full commit hash"
     echo "$3" | grep -qxE '[0-9]+' || die "'$3' is not a run id"
     [ -z "${4:-}" ] || [ "$4" = --dry-run ] || die "unknown option '$4'"
     require publish; publish "$@" ;;
esac
