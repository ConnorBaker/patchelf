#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
repo=$(git -C "$here" rev-parse --show-toplevel)
sdk=$(dirname "$(command -v lean)")
batteries=${BATTERIES_REPO:-$repo/editor/proofs/.lake/packages/batteries}
stage=$(mktemp -d)
trap 'rm -rf -- "$stage"' EXIT
pin=17b7f02a6a2aaf53c8f4bc74701d484c5f056f0a
git -C "$repo" archive "$pin" editor | tar -x -C "$stage"
(cd "$stage/editor" && lake build patchelf)
cd "$stage"
editor="$stage/editor/.lake/build/bin/patchelf"
expected=bd138918868a2fb65d392b8d961834d8ec33048dfd08a23e223560033b8f2036
printf '%s  %s\n' "$expected" "$editor" | sha256sum -c -
mkdir -p Batteries/Lean
git -C "$batteries" show 4af7237d146261353907b06a01b6f3fc06cfa067:Batteries/Lean/LawfulMonad.lean > Batteries/Lean/LawfulMonad.lean
export LEAN_PATH="$stage:$stage/editor/.lake/build/lib/lean"
lean -o Batteries/Lean/LawfulMonad.olean Batteries/Lean/LawfulMonad.lean
cp "$here"/*.lean .
for mod in SearchPlan Actual Build Sources Ablations Registered Bench; do
    opts=()
    if [[ $mod = SearchPlan || $mod = Bench ]]; then opts=(-c "$mod.c"); fi
    lean -DwarningAsError=true -o "$mod.olean" "${opts[@]}" "$mod.lean"
done
leanchecker --fresh Registered
c++ -I "$sdk/../include" -fPIC -O2 -ffunction-sections -fdata-sections -c editor/Editor/output.cpp -o output.o
leanc -O3 -Wl,--gc-sections -o bench Bench.c SearchPlan.c editor/.lake/build/ir/Editor/*.c.o.export output.o

mkdir -p multi/wrong multi/right
cat > provider.c <<'C'
int answer(void) { return 73; }
C
cat > main.c <<'C'
extern int answer(void);
int main(void) { return answer(); }
C
"$sdk/clang" --target=i386-linux-gnu -fuse-ld="$sdk/ld.lld" -fPIC -shared -nostdlib -Wl,-soname,libanswer.so provider.c -o multi/wrong/libanswer.so
cc -fPIC -shared -nostdlib -Wl,-soname,libanswer.so provider.c -o multi/right/libanswer.so
cc main.c -Lmulti/right -lanswer -Wl,-rpath,"$stage/multi/wrong:$stage/multi/right" -o multi/requester
"$editor" --shrink-rpath --output multi/shrunk multi/requester
"$editor" --build-resolution-cache --output multi/cache multi/requester
./bench multi/requester "$@"
./bench fresh multi/requester multi/shrunk multi/cache
[[ $("$editor" --print-rpath multi/shrunk) = "$stage/multi/right" ]]
readelf -p .note.nixos.ldcache multi/cache
assert_guest() {
    local expected=$1 executable code
    for executable in multi/requester multi/shrunk multi/cache; do
        code=0
        "$executable" || code=$?
        [[ "$code" = "$expected" ]]
    done
}
assert_guest 73
touch -d '@123456789' multi/cache
original_cache=$(sha256sum multi/cache)
"$editor" --build-resolution-cache multi/cache
[[ "$original_cache" = "$(sha256sum multi/cache)" && "$(stat -c %Y multi/cache)" = 123456789 ]]
mv multi/right/libanswer.so multi/right/withheld
assert_guest 127

if [[ ${BENCHMARK:-0} = 1 ]]; then
    python3 - <<'PY'
import itertools
import random
import statistics
import subprocess

runs = list(itertools.product(["shrink", "build"], ["old", "plan"], range(7)))
random.Random(11).shuffle(runs)
samples = {}
for kind, impl, _ in runs:
    command = ["./bench", "bench", kind, impl, "64", "64", "40"]
    result = subprocess.check_output(command, text=True)
    elapsed = int(result.split("total ns ")[1].split(",")[0])
    samples.setdefault((kind, impl), []).append(elapsed / 40)
for name, values in sorted(samples.items()):
    print(name, "nanoseconds per operation", values, "median", statistics.median(values))
PY
fi
