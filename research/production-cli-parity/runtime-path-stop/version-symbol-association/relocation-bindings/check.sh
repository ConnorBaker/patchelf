#!/bin/sh
# Compile the additional proof against an established c3154aa9 Lean library.
set -eu
: "${LEAN:?set LEAN to the Lean 4.29.1 executable}"
: "${PRODUCT_IMPORTS:?set PRODUCT_IMPORTS to the built c3154aa9 project and CLI package libraries}"
dir=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
dest=$(mktemp -d)
tar xzf "$dir/frame-parents.tar.gz" -C "$dest"
cp "$dir/ImportFrame.lean" "$dir/ImportResource.lean" "$dest"
export LEAN_PATH="$dest:$PRODUCT_IMPORTS"
cd "$dest"
for m in Patchelf/Elf/ClassViewFrame SectionSupport VirtualRecord RuntimeSupport DemandSupport Certify ImportFrame ImportResource; do
  "$LEAN" -DwarningAsError=true -o "$m.olean" "$m.lean"
done
if [ "$#" -eq 2 ]; then "$LEAN" --run "$dir/SourceCase.lean" "$1" "$2"; fi
