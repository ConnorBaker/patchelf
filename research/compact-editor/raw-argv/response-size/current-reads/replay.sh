#!/bin/bash
# Bounded GNU package replay. Run unprivileged on AArch64 with the pinned SDK.
set -eu
here=$(cd "$(dirname "$0")" && pwd)
repo=$(git -C "$here" rev-parse --show-toplevel)
base=fd0e939c8d4937ed62097594a6cff262b8187935
upstream=2b4b49d36b62690860414dd127f567be4f1f3208
: "${SDK_BIN:?directory containing the pinned Lean, Lake, clang and ld.lld}"
export PATH="$SDK_BIN:$PATH"
receipt=
if [ "$#" -gt 0 ]; then receipt=$(realpath -m "$1"); fi
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
mkdir "$work/cpp"
git -C "$repo" archive "$upstream" src | tar -x -C "$work/cpp"
cd "$work/cpp"
c++ -std=c++17 -O2 -D_FILE_OFFSET_BITS=64 '-DPACKAGE_STRING="patchelf 0.19.3"' \
    src/patchelf.cc -o "$work/upstream"
for variant in selected split bounded ordered filesonly; do
    dir="$work/$variant"
    mkdir "$dir"
    git -C "$repo" archive "$base" editor | tar -x -C "$dir"
    cd "$dir"
    if [ "$variant" != selected ]; then patch -s -p1 < "$here/files-only.patch"; fi
    case "$variant" in split|bounded|ordered) patch -s -p1 < "$here/all-three.patch";; esac
    case "$variant" in
        split) patch -s -p1 < "$here/earlier-split.patch";;
        ordered) patch -s -p1 < "$here/search-order.patch";;
    esac
    cd editor
    lake build patchelf
    cp .lake/build/bin/patchelf "$work/$variant.native"
    if [ -n "${BATTERIES_TREE:-}" ]; then
        mkdir -p proofs/.lake/packages
        cp -a "$BATTERIES_TREE" proofs/.lake/packages/batteries
    fi
    sh proofs/check
    if [ "$variant" = ordered ]; then
        {
            echo 'import Editor.Header'
            git -C "$repo" show "$base:editor/Editor/Header.lean" | sed -n '/^def check /,/^$/p' | sed 's/^def check /private def originalCheck /'
            echo 'example (b : ByteArray) : Editor.Header.check b = originalCheck b := rfl'
        } > HeaderAgreement.lean
        lake env lean -DwarningAsError=true HeaderAgreement.lean
    fi
    case "$variant" in
        filesonly) client=OriginalFile;;
        ordered) client=Admission;;
        *) client=;;
    esac
    if [ -n "$client" ]; then
        cp "$here/$client.lean" "proofs/$client.lean"
        cd proofs
        lake env lean -DwarningAsError=true -o ".lake/build/lib/lean/$client.olean" "$client.lean"
        lake env leanchecker --fresh "$client"
    fi
    cd "$work"
    rm -rf -- "$dir"
done
cd "$work"
mkdir fixtures
git -C "$repo" archive "$base" research/compact-editor/raw-argv/replay.py | tar -x -C fixtures
python3 -B "$here/files.py" "$work/packages" "$work/fixtures" "$work/upstream" \
    "$work"/{selected,split,bounded,ordered,filesonly}.native
if [ -n "$receipt" ]; then gzip -c "$work/files.json" > "$receipt"; fi
