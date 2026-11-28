#!/usr/bin/env bash
# Run from the repository root with built broader editor/proof facets and the matching SDK.
set -euo pipefail
root=$(pwd); save=; candidate=; marked=
if [[ ${1:-} == --marked-fixtures ]]; then
    marked=$(realpath -m "${2:?new output directory}")
elif [[ ${1:-} == --prepare ]]; then
    save=$(realpath -m "${2:?new output directory}")
elif [[ ${1:-} == --exercise ]]; then
    candidate=$(realpath "${2:?candidate executable}")
else
    lean=$(realpath "${1:?Lean executable}"); mathlib=$(realpath "${2:-../mathlib4}")
fi
editor="$root/editor/.lake/build/bin/patchelf"; dir="$root/research/denotation/package-binding"
tmp=$(mktemp -d); trap 'rm -rf -- "$tmp"' EXIT
cd "$tmp"
testroot=/tmp/elf-format-suite.CSK8BBKA/up/tests
paths="$testroot/scratch/add-rpath"
for f in main foo bar; do
    if [[ -n $marked ]]; then git -C "$root" show "2b4b49d36:tests/$f.c" > "$f.c"; else cp "$root/tests/$f.c" .; fi
    /usr/bin/gcc -fpic -g -O2 "-fdebug-prefix-map=$tmp=$testroot" -c "$f.c"
done
/usr/bin/gcc -fpic -g -O2 -Wl,--disable-new-dtags -shared -L. "-Wl,-rpath,$testroot/no-such-path" -o libbar.so bar.o
/usr/bin/gcc -fpic -g -O2 -Wl,--disable-new-dtags -shared -L. -o libfoo.so foo.o -lbar
/usr/bin/gcc -fpic -g -O2 -Wl,--disable-new-dtags -Wl,-rpath-link=. -L. -o main main.o -lfoo
if [[ -n $marked ]]; then
    /usr/bin/gcc -g -O2 "-fdebug-prefix-map=$tmp=$testroot" -c -o main_emit_relocs-main.o main.c
    /usr/bin/gcc -g -O2 -Wl,--disable-new-dtags -Wl,-rpath-link=. -L. -Wl,--emit-relocs -o main-emit-relocs main_emit_relocs-main.o -lfoo
    mkdir -- "$marked"
    cp -- main main-emit-relocs libfoo.so libbar.so "$marked/"
    exit
fi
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
    cp -- main libfoo.so libbar.so before after condaanswer conda-final "$save/"
    exit
fi
if [[ -n $candidate ]]; then
    # These two source certificates select exact bytes. Check the ordinary in-place requests.
    check_pair() {
        local input=$1 expected=$2
        shift 2
        cp -p "$input" actual
        cp -p "$input" printed
        "$editor" --print-rpath "$input" > old-path
        "$candidate" "$@" actual > bare-stdout
        "$candidate" --print-rpath "$@" printed > printed-stdout
        test ! -s bare-stdout
        cmp old-path printed-stdout
        cmp "$expected" actual
        cmp actual printed
    }
    check_process() {
        local app=$1 expected=$2 owner=${3:-} mode rc
        local -a envs=(env -u LD_LIBRARY_PATH -u LD_PRELOAD -u LD_AUDIT -u LD_BIND_NOW)
        for mode in lazy now; do
            local -a command=("${envs[@]}")
            if [[ $mode == now ]]; then command+=(LD_BIND_NOW=1); fi
            rc=0
            "${command[@]}" "$app" > process-out 2> process-err || rc=$?
            test "$rc" = "$expected" || { cat process-err >&2; return 1; }
            if [[ -n $owner ]]; then test "$(cat process-out)" = "$owner"; fi
        done
    }
    check_pair before after --force-rpath --add-rpath "$paths/libsB"
    mkdir libsA libsB
    cp libfoo.so libsA/
    cp libbar.so libsB/
    "$candidate" --force-rpath --set-rpath '$ORIGIN/libsA:$ORIGIN/libsB' actual
    check_process ./actual 46
    mv libsB/libbar.so parked
    check_process ./actual 127
    mv parked libsB/libbar.so
    check_process ./actual 46

    check_pair condaanswer conda-final --force-rpath --set-rpath '$ORIGIN/../lib'
    cp -p actual pkg/bin/condaanswer
    check_process pkg/bin/condaanswer 73 "$tmp/pkg/lib/libcondaanswer.so.1"
    mv pkg moved
    check_process moved/bin/condaanswer 73 "$tmp/moved/lib/libcondaanswer.so.1"
    "$candidate" --replace-needed libcondaanswer.so.1 libcondaanswer.so.2 moved/bin/condaanswer
    "$candidate" --print-needed moved/bin/condaanswer > moved-needed
    rg -Fxq libcondaanswer.so.2 moved-needed
    if rg -Fxq libcondaanswer.so.1 moved-needed; then exit 1; fi
    check_process moved/bin/condaanswer 127
    mv moved/lib/libcondaanswer.so.{1,2}
    check_process moved/bin/condaanswer 73 "$tmp/moved/lib/libcondaanswer.so.2"
    mv moved/lib/libcondaanswer.so.2 parked
    check_process moved/bin/condaanswer 127
    mv parked moved/lib/libcondaanswer.so.2
    check_process moved/bin/condaanswer 73 "$tmp/moved/lib/libcondaanswer.so.2"
    exit
fi
export LEAN_PATH="$tmp:$root/editor/proofs/.lake/build/lib/lean:$root/editor/.lake/build/lib/lean:$root/theory/.lake/build/lib/lean:$mathlib/.lake/build/lib/lean"
for dep in "$mathlib"/.lake/packages/*/.lake/build/lib/lean; do LEAN_PATH+=":$dep"; done
cp "$root/research/dynamic-path-window/insertion/placement/comparison/runtime-newtext/primary/sources/FiniteNeed.lean" "$dir/../PackageBinding.lean" "$dir/ElfInput.lean" .
for s in FiniteNeed PackageBinding ElfInput; do "$lean" -o "$s.olean" "$s.lean"; done
"$lean" -DwarningAsError=true --run "$dir/StableVersionInputs.lean" before "$paths/libsA:$paths/libsB" after
"$lean" -DwarningAsError=true --run "$dir/StableVersionInputs.lean" condaanswer '$ORIGIN/../lib' conda-final
