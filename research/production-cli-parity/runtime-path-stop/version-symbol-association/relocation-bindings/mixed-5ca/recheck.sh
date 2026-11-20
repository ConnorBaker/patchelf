#!/bin/sh
set -eu
: "${LEAN:?path to Lean 4.29.1 executable}"
: "${PROJECT:?5ca built project library directory}"
dir=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
dest=$(mktemp -d)
cd "$dest"
cp -as "$PROJECT/." .
tar xzf "$dir/frames.tar.gz"
cp "$dir/DefinitionFrame.lean" "$dir/MixedImports.lean" .
export LEAN_PATH="$dest${CLI_IMPORTS:+:$CLI_IMPORTS}"
for m in Patchelf/Elf/ClassViewFrame SectionSupport VirtualRecord AuxiliaryFoldEq RuntimeSupport DemandSupport Certify ImportFrame Dirty ImportResource DefinitionFrame MixedImports; do
  test ! -L "$m.olean"
  "$LEAN" -DwarningAsError=true -o "$m.olean" "$m.lean"
done
if [ "$#" -eq 3 ]; then "$LEAN" --run "$dir/MixedCase.lean" "$1" "$2" "$3"; fi
