#!/usr/bin/env bash
set -eu
: "${ELF_LIB:?exact e77f5b86 Lean product library directory}"
: "${MATH_LIBS:?Lean paths for mathlib v4.29.1 and its libraries}"
: "${CLI_LIB:?matching Cli library directory}"
here=$(cd "$(dirname "$0")" && pwd)
repo=$(git -C "$here" rev-parse --show-toplevel)
stage=$(mktemp -d)
cd "$stage"
for mod in SourceRow Direct; do
  git -C "$repo" show "f0ca9811:research/lean-api-audits/cache-field-compaction/$mod.lean" > "$mod.lean"
done
git -C "$repo" show 462cf4cc:research/production-cli-parity/installed-nix-version-needs/new-spelling/cached-original/paired-object-transport/mathlib/TableIdentity.lean >TableIdentity.lean
cp "$here"/{FiniteEdge,Run}.lean .
export LEAN_PATH="$stage:$ELF_LIB:$CLI_LIB:$MATH_LIBS"
for mod in TableIdentity Direct SourceRow FiniteEdge; do
  "${LEAN:-lean}" -DwarningAsError=true -o "$mod.olean" "$mod.lean"
done
if (( $# > 0 )); then "${LEAN:-lean}" -DwarningAsError=true --run Run.lean "$@"; fi
