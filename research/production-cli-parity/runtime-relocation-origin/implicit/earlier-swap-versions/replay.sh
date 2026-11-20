#!/usr/bin/env bash
set -eu
pkg=$(cd "$(dirname "$0")" && pwd)
before="$pkg/../earlier-swap-refusal"
lean=$(realpath "$1")
repo=$(realpath "$2")
up=$(realpath "$3")
[[ $(git -C "$repo" rev-parse HEAD) == eed16cfa19699af010f55ccafcdfa1b830ea576c ]]
[[ -s "$up/OriginalObservations.olean" && -s "$up/NoteFrameCapture.olean" ]]
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cd "$work"
mkdir local
cp "$before"/{EarlierStored,EarlierRoles}.lean .
cp "$pkg"/*.lean .
export LEAN_PATH="$work/local:$up:$repo/lean/.lake/build/lib/lean"
for m in EarlierStored EarlierRoles EarlierOne FinishRejected EarlierGNU EarlierSelected; do
  "$lean" -j1 -DwarningAsError=true -o "local/$m.olean" "$m.lean"
done
cat > Audit.lean <<'LEAN'
import EarlierSelected
#print axioms VersionWord.Joint.earlierRejected
LEAN
"$lean" -j1 Audit.lean
for f in absent count-one; do gzip -cd "$before/cases/$f.gz" > "$f"; done
sha256sum -c "$before/source.sha256"
"$lean" -j1 -DwarningAsError=true --run EarlierCheck.lean absent count-one > results
diff -u "$pkg/expected.txt" results
