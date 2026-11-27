#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../../.." && pwd)
temp=$(mktemp -d)
trap 'rm -rf "$temp"' EXIT
base=$(lake --dir "$root/theory" env printenv LEAN_PATH)
export LEAN_PATH="$temp:$base"
mkdir -p "$temp/ElfTheory"
cp -as "$root/theory/.lake/build/lib/lean/ElfTheory/." "$temp/ElfTheory/"
# Replace only the temporary symlink. The selected Lake build remains read-only.
rm "$temp/ElfTheory/Removal.olean"
cp "$root/theory/ElfTheory/Removal.lean" "$temp/ElfTheory/"
patch -s -d "$temp" -p1 < "$here/removal.patch"
build() {
    lean -DwarningAsError=true --root="$1" -o "$2" "$3"
}
build "$here/.." "$temp/IntervalAssignments.olean" "$here/../IntervalAssignments.lean"
for name in SliceName SliceSearch SliceRoles; do
    build "$here" "$temp/$name.olean" "$here/$name.lean"
done
build "$temp" "$temp/ElfTheory/Removal.olean" "$temp/ElfTheory/Removal.lean"
build "$here" "$temp/CoreRouted.olean" "$here/CoreRouted.lean"
if [[ $# -gt 0 ]]; then
    package=$(realpath "$1")
else
    python3 - "$here/../package-observation.py" "$temp" <<'PY'
from pathlib import Path
import runpy
import subprocess
import sys
inputs = runpy.run_path(sys.argv[1])
directory = Path(sys.argv[2])
library = inputs["fixture"]["NIX"] / "libz.so.1"
(directory / "package.c").write_text(inputs["PROGRAM"])
subprocess.run(["cc", "-fuse-ld=bfd", "-nostdlib", "-fPIC", "-shared",
                "-Wl,--build-id=sha1,--hash-style=both,-rpath," + str(library.parent),
                directory / "package.c", library, "-o", directory / "package.so"], check=True)
PY
    package="$temp/package.so"
fi
lean -DwarningAsError=true --run "$here/PackageCheck.lean" "$package"
if [[ -f "$here/ChoiceCheck.lean" ]]; then
    lean -DwarningAsError=true --run "$here/ChoiceCheck.lean"
fi
