#!/usr/bin/env bash
# Run from the repository root with built broader editor/proof facets and the matching SDK.
set -euo pipefail
root=$(pwd); save=
if [[ ${1:-} == --prepare ]]; then
    save=$(realpath -m "${2:?new output directory}")
else
    lean=$(realpath "${1:?Lean executable}"); mathlib=$(realpath "${2:-../mathlib4}")
fi
editor="$root/editor/.lake/build/bin/patchelf"; dir="$root/research/denotation/package-binding"
tmp=$(mktemp -d); trap 'rm -rf -- "$tmp"' EXIT
cd "$tmp"
testroot=/tmp/elf-format-suite.CSK8BBKA/up/tests
paths="$testroot/scratch/add-rpath"
for f in main foo bar; do
    cp "$root/tests/$f.c" .
    /usr/bin/gcc -fpic -g -O2 "-fdebug-prefix-map=$tmp=$testroot" -c "$f.c"
done
/usr/bin/gcc -fpic -g -O2 -Wl,--disable-new-dtags -shared -L. "-Wl,-rpath,$testroot/no-such-path" -o libbar.so bar.o
/usr/bin/gcc -fpic -g -O2 -Wl,--disable-new-dtags -shared -L. -o libfoo.so foo.o -lbar
/usr/bin/gcc -fpic -g -O2 -Wl,--disable-new-dtags -Wl,-rpath-link=. -L. -o main main.o -lfoo
"$editor" --force-rpath --add-rpath "$paths/libsA" --output before main
"$editor" --force-rpath --add-rpath "$paths/libsB" --output after before

recipe="$root/research/compact-editor/raw-provider/nix-fixup/multiple/release-matrix/resolver-5738d9a6/conda/build.sh"
PREFIX="$tmp/pkg" bash "$recipe"
old=/tmp/patchelf-conda-slice-release.ddu4nPlC/same-prefix/build-default/_h_env
for ((i=0;i<18;i++)); do old+=_placehold; done
/usr/bin/cc app.c pkg/lib/libcondaanswer.so.1 -ldl "-Wl,-rpath,$old/lib" -o condaanswer
"$editor" --force-rpath --set-rpath '$ORIGIN/../lib' --output conda-final condaanswer
sha256sum -c <<'SHA'
bd39c500c5dd1194e14113974ddba255e7e4fa69585fe2af288e4191a7a13502  main
a87e9f13dff21a526150bb887f4c05e098cd885722e33a49bbe8125ca86b184a  before
d0796417a4ea892f1a5dd4602b2786efcce911ca63342891c32bc2c54267a289  after
38922684fd95b2ad14679acee94ecd298fbadc20996f04050ab53028eb2e4005  condaanswer
a13680f4341431074910042794ef27b62a818adba590b5173a8f2071ac09cbd8  conda-final
SHA
if [[ -n $save ]]; then
    mkdir -- "$save"
    cp -- before after condaanswer conda-final "$save/"
    exit
fi
export LEAN_PATH="$tmp:$root/editor/proofs/.lake/build/lib/lean:$root/editor/.lake/build/lib/lean:$root/theory/.lake/build/lib/lean:$mathlib/.lake/build/lib/lean"
for dep in "$mathlib"/.lake/packages/*/.lake/build/lib/lean; do LEAN_PATH+=":$dep"; done
cp "$root/research/dynamic-path-window/insertion/placement/comparison/runtime-newtext/primary/sources/FiniteNeed.lean" "$dir/../PackageBinding.lean" "$dir/ElfInput.lean" .
for s in FiniteNeed PackageBinding ElfInput; do "$lean" -o "$s.olean" "$s.lean"; done
"$lean" -DwarningAsError=true --run "$dir/StableVersionInputs.lean" before "$paths/libsA:$paths/libsB" after
"$lean" -DwarningAsError=true --run "$dir/StableVersionInputs.lean" condaanswer '$ORIGIN/../lib' conda-final
