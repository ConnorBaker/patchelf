#!/usr/bin/env bash
set -eu
pkg=$(cd "$(dirname "$0")" && pwd)
prior="$pkg/../mapped-provider-frame"
roles="$pkg/../provider-string-roles"
lean=$(realpath "$1")
repo=$(realpath "$2")
[[ $(git -C "$repo" rev-parse HEAD) == 6ee835239f1b916cd8643f5d5b97a0c75531eb5e ]]
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cd "$work"
mkdir imports
cp -as "$repo/lean/.lake/build/lib/lean/Patchelf" imports/Patchelf
cp -r "$prior/Patchelf" .
cp "$prior"/MappedTable{Frame,Capture}.lean .
cp "$roles/selector"/{NoteMemoryView,MappedElection}.lean "$roles"/{StringRolesFrame,LinkedStringFrame}.lean .
cp "$pkg/../joint-needed-role-rows"/NeededRole{Rows,Source,Change}.lean .
cp "$pkg"/*.lean .
export LEAN_PATH="$work/imports"
for m in Patchelf/Elf/ClassViewFrame Patchelf/Elf/ClassDynamicReadback MappedTableFrame MappedTableCapture NoteMemoryView MappedElection LinkedStringFrame StringRolesFrame NeededRoleRows NeededRoleSource NeededRoleChange EarlierStored EarlierRoles AbsentRepair EarlierAbsent EarlierWitness; do
  [[ ! -e "imports/$m.olean" ]]
  "$lean" -j1 -DwarningAsError=true -o "imports/$m.olean" "$m.lean"
done
cat > Audit.lean <<'LEAN'
import EarlierWitness
open Patchelf.Elf.NeededReplacement
#print axioms earlier_refuses
#print axioms earlierAbsent
LEAN
"$lean" -j1 Audit.lean
for f in absent count-one; do gzip -cd "$pkg/cases/$f.gz" > "$f"; done
sha256sum -c "$pkg/source.sha256"
"$lean" -j1 -DwarningAsError=true --run EarlierMain.lean absent count-one > result
diff -u "$pkg/expected.txt" result
