#!/bin/sh
# Compile the additional proof against an established 3172c89b Lean library.
set -eu
: "${LEAN:?set LEAN to the Lean 4.29.1 executable}"
: "${PRODUCT_IMPORTS:?set PRODUCT_IMPORTS to the built 3172c89b project and CLI package libraries}"
dir=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
dest=$(mktemp -d)
# Lean resolves the Patchelf namespace at one root. Materialize a single
# symlink view without writing into the pinned production libraries.
python3 - "$dest" "$PRODUCT_IMPORTS" <<'PYTHON'
import os, sys
from pathlib import Path
dest = Path(sys.argv[1])
for root in map(Path,sys.argv[2].split(os.pathsep)):
    for source in root.rglob('*'):
        if not source.is_file() or not ('.olean' in source.name or source.suffix == '.ir'):
            continue
        target = dest/source.relative_to(root)
        if not target.exists():
            target.parent.mkdir(parents=True,exist_ok=True)
            target.symlink_to(source.resolve())
PYTHON
tar xzf "$dir/../frame-parents.tar.gz" -C "$dest"
cp "$dir/../ImportFrame.lean" "$dir/ImportResource.lean" "$dir/Dirty.lean" "$dir/Certify.lean" "$dest"
export LEAN_PATH="$dest:$PRODUCT_IMPORTS"
cd "$dest"
for m in Patchelf/Elf/ClassViewFrame SectionSupport VirtualRecord RuntimeSupport DemandSupport Certify Dirty ImportFrame ImportResource; do
  "$LEAN" -DwarningAsError=true -o "$m.olean" "$m.lean"
done
if [ "$#" -eq 2 ]; then "$LEAN" --run "$dir/../SourceCase.lean" "$1" "$2"; fi
