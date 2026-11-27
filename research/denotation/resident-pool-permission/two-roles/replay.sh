#!/usr/bin/env bash
# Run from the root of the research checkout, with the pinned Lean toolchain on PATH.
set -euo pipefail
case_dir="$PWD/research/denotation/resident-pool-permission/two-roles"
study=$(mktemp -d)
trap 'rm -rf -- "$study"' EXIT
git archive 9ca5f27eb theory editor | tar -xf - -C "$study"
git show 1e9484c74:theory/ElfTheory/ExistingBytes.lean > "$study/theory/ElfTheory/ExistingBytes.lean"
patch -s -p1 -d "$study" < "$case_dir/caller.patch"
cp "$case_dir/Neutral.lean" "$study/theory/ElfTheory/Neutral.lean"
build="$study/providers"
mkdir -p "$build" "$study/lookup/fresh-private.so" "$study/withdrawn"
for item in base.so:31 fresh-private.so:79; do
    so=${item%:*}
    echo "int answer(void) { return ${item#*:}; }" |
        cc -shared -nostdlib -fPIC "-Wl,-soname,$so" -x c - -o "$build/$so"
done
cp "$build/base.so" "$study/lookup/fresh-private.so/"
cp "$build/base.so" "$study/withdrawn/"
echo 'SECTIONS { HIDDEN(__package_scratch_begin = .); . += 128; HIDDEN(__package_scratch_end = .); } INSERT AFTER .text;' > "$study/reserve.ld"
cc -shared -nostdlib -fPIC "-Wl,-z,noseparate-code,--hash-style=both,--spare-dynamic-tags=5,-z,now,-T,$study/reserve.ld" \
   -x c - -x none "$build/base.so" -o "$study/original" <<'C'
extern int answer(void); int call(void){return answer();}
__asm__(".section .rodata\n.balign 8192\n.byte 42\n.previous");
C
# Give the unrelated, already-tested zero-tail constructor an occupied first byte.
read -r pos len < <(python3 - "$study/original" <<'PY'
import struct, subprocess, sys
from pathlib import Path
f = Path(sys.argv[1]); b = bytearray(f.read_bytes())
syms = {name: int(val,16) for line in subprocess.check_output(['nm',f], text=True).splitlines()
        if len(words := line.split()) == 3 for val,_,name in [words] if name.startswith('__package_scratch_')}
lo, hi = syms['__package_scratch_begin'], syms['__package_scratch_end']
ph, = struct.unpack_from('<Q',b,32)
stride, count = struct.unpack_from('<HH',b,54)
load, = [p for i in range(count) if (p:=struct.unpack_from('<IIQQQQQQ',b,ph+i*stride))[0]==1 and p[3]<=lo<hi<=p[3]+p[5]]
b[load[2]+load[5]]=42; f.write_bytes(b)
print(lo-load[3]+load[2], hi-lo)
PY
)
root="$PWD"
cd "$study/theory"
lake build >/dev/null
lake env lean -DwarningAsError=true "$case_dir/Packing.lean"
lake env lean --run "$case_dir/Control.lean" "$study/original" fresh-private.so "$study" "$pos" "$len"
lake env lean --run "$case_dir/Mips.lean" "$root/tests/no-rpath-prebuild/no-rpath-mips" "$root/tests/no-rpath-prebuild/no-rpath-mipsel"
cd "$study/lookup"
call='import ctypes,sys; print(ctypes.CDLL(sys.argv[1]).call())'
test "$(LD_LIBRARY_PATH="$build" python3 -c "$call" "$study/original")" = 31
test "$(env -u LD_LIBRARY_PATH python3 -c "$call" "$study/set-free")" = 31
test "$(LD_LIBRARY_PATH="$build" python3 -c "$call" "$study/add-free")" = 79
if LD_LIBRARY_PATH="$study/withdrawn" python3 -c "$call" "$study/add-free" 2>"$study/lost"; then exit 1; fi
rg -q 'fresh-private.so' "$study/lost"
test -e "$study/set-prior" && test ! -e "$study/add-prior"
cmp "$study/set-free" "$study/set-adjacent"
cmp "$study/add-free" "$study/add-adjacent"
sha256sum "$study/original" "$study/stage-free" "$study/set-free" "$study/add-free"
