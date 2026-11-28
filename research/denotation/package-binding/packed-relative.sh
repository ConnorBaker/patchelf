#!/usr/bin/env bash
# Provide f484, 550d and the Lean SDK bin/. Optional arguments exercise the shared decoder.
set -euo pipefail
baseline=$(realpath "$1")
frame=$(realpath "$2")
sdk=$(realpath "$3")
candidate=
facets=
if (( $# >= 4 )); then candidate=$(realpath "$4"); fi
if (( $# >= 5 )); then facets=$(realpath "$5"); fi
repo=$(git rev-parse --show-toplevel)
recipe="$repo/research/compact-editor/raw-provider/nix-fixup/multiple/release-matrix/resolver-5738d9a6/conda/build.sh"
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
cd "$work"
PREFIX="$PWD/recipe" bash "$recipe"
old='$ORIGIN/../original-provider-dir'
new='$ORIGIN/../lib'
provider=libcondaanswer.so.1
mkdir -p prefix/{bin,original-provider-dir}
cp "recipe/lib/$provider" prefix/original-provider-dir
observe() {
    local want="$1" owner="$2" status=0
    env -u LD_LIBRARY_PATH -u LD_PRELOAD -u LD_BIND_NOW "${binding[@]}" "$dir/bin/request" >call.out 2>call.err || status=$?
    test "$status" = "$want"
    if [[ $want == 73 ]]; then test "$(cat call.out)" = "$dir/$owner/$provider"
    else grep -Fq "$provider" call.err; fi
}
for mode in nopack pack; do
    /usr/bin/cc -B"$sdk" -fuse-ld=lld app.c "recipe/lib/$provider" -ldl "-Wl,-rpath,$old" \
        -Wl,-z,lazy "-Wl,-z,$mode-relative-relocs" -o "$mode"
    readelf -dW "$mode" >dynamic
    grep -q '(VERSYM)' dynamic
    if grep -q 'BIND_NOW' dynamic; then exit 1; fi
    if [[ $mode == pack ]]; then grep -q '(RELR)' dynamic
    elif grep -q '(RELR)' dynamic; then exit 1; fi
    dir="$PWD/prefix"
    install "$mode" "$dir/bin/request"
    for eager in 0 1; do binding=(); if (( eager )); then binding=(LD_BIND_NOW=1); fi
        observe 73 original-provider-dir
    done
    for tool in baseline frame; do
        for print in bare printed; do
            flags=(); if [[ $print == printed ]]; then flags=(--print-rpath); fi
            out="$mode.$tool.$print"; status=0
            "${!tool}" "${flags[@]}" --set-rpath "$new" --output "$out" "$mode" >stdout 2>stderr || status=$?
            if [[ $print == printed ]]; then printf '%s\n' "$old" | cmp -s - stdout; else test ! -s stdout; fi
            if [[ $tool == frame && $mode == pack ]]; then
                test "$status" = 1 && test ! -e "$out" && grep -q 'no forced local-key transposition' stderr || exit 1
            else test "$status" = 0 && test -f "$out" || exit 1; fi
        done
        if [[ -f $mode.$tool.bare ]]; then
            cmp "$mode.$tool."{bare,printed}
            cmp <("$baseline" --print-needed "$mode") <("$baseline" --print-needed "$mode.$tool.bare")
            cmp <(readelf -VW "$mode") <(readelf -VW "$mode.$tool.bare")
        fi
    done
    sha256sum "$mode" "$mode.baseline.bare"
done
cmp nopack.{baseline,frame}.bare
mv prefix relocated
dir="$PWD/relocated"
mv "$dir/original-provider-dir" "$dir/lib"
for out in *.bare; do
    install "$out" "$dir/bin/request"
    test "$("$baseline" --print-rpath "$dir/bin/request")" = "$new"
    for eager in 0 1; do binding=(); if (( eager )); then binding=(LD_BIND_NOW=1); fi
        observe 73 lib
        mv "$dir/lib/$provider" withdrawn
        observe 127 lib
        mv withdrawn "$dir/lib/$provider"
        observe 73 lib
    done
done
readelf -rW pack | sed -n '/\.relr\.dyn/,/^$/p'
LEAN_PATH="$repo/editor/.lake/build/lib/lean:$repo/theory/.lake/build/lib/lean:$HOME/Packages/mathlib4/.lake/packages/batteries/.lake/build/lib/lean" \
    "$sdk/lean" --run "$repo/research/denotation/package-binding/PackedRelative.lean" pack pack.baseline.bare
if [[ -n $candidate ]]; then
    python3 -B "$repo/research/denotation/package-binding/packed-fold.py" "$baseline" "$frame" "$candidate"
fi
if [[ -n $facets ]]; then
    LEAN_PATH="$facets:$repo/editor/.lake/build/lib/lean:$repo/editor/proofs/.lake/packages/batteries/.lake/build/lib/lean" \
        "$sdk/lean" -DwarningAsError=true --run "$repo/research/denotation/package-binding/PackedFold.lean" \
        pack pack.candidate addend at-debug at-versym
fi
