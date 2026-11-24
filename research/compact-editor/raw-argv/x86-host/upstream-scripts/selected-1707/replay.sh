#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
repo=$(git -C "$here" rev-parse --show-toplevel)
: "${X86_SDK:?}" "${CROSS_ROOT:?}" "${GUEST_DEBS:?}" "${CLANG:?}" "${LLD:?}"
: "${X86_KERNEL:?}" "${QEMU_SYSTEM_X86_64:?}" "${X86_STATIC_BUSYBOX:?}"
work=$(mktemp -d)
trap 'chmod -R u+w "$work"; rm -r -- "$work"' EXIT
cd "$work"
mkdir -p product reference vm/{src,tmp,sbin,dev,sys,proc,etc,usr/bin}
git -C "$repo" archive 1707d35e2c99a62d6bb8ca019fb0d80d106abc74 editor | tar xf - -C product
git -C "$repo" archive 2b4b49d36b62690860414dd127f567be4f1f3208 | tar xf - -C reference
(cd product/editor && lake build patchelf && python3 -B "$here/../../cross_build.py" "$PWD" "$X86_SDK" "$CROSS_ROOT" "$CLANG" "$LLD" "$work/vm/src/lean")
(cd reference && export PATH="$CROSS_ROOT/usr/bin:$PATH" LD_LIBRARY_PATH="$CROSS_ROOT/usr/lib/aarch64-linux-gnu"
  ./bootstrap.sh
  CC="$CROSS_ROOT/usr/bin/x86_64-linux-gnu-gcc-13 --sysroot=$CROSS_ROOT" \
    CXX="$CROSS_ROOT/usr/bin/x86_64-linux-gnu-g++-13 --sysroot=$CROSS_ROOT" ./configure --host=x86_64-linux-gnu
  make -C src -j4)
cp reference/src/patchelf vm/src/cpp
for pkg in "$GUEST_DEBS"/*.deb; do dpkg-deb -x "$pkg" vm; done
cp -a reference/{tests,completions,aclocal.m4,config.status,configure,configure.ac,m4,build-aux} vm/
cp "$X86_STATIC_BUSYBOX" vm/usr/bin/busybox
for name in bin lib lib64 sbin; do
  mkdir -p "vm/usr/$name"
  if [[ -d "vm/$name" && ! -L "vm/$name" ]]; then
    cp -a "vm/$name/." "vm/usr/$name/"
    rm -r -- "vm/$name"
  fi
  [[ -e "vm/$name" ]] || ln -s "usr/$name" "vm/$name"
done
for pair in sh:busybox awk:mawk cc:gcc-13 gcc:gcc-13 c++:g++-13 g++:g++-13; do
  ln -sf "${pair#*:}" "vm/usr/bin/${pair%:*}"
done
patch -o vm/init "$here/../guest.sh" "$here/guest.patch"
cp "$here/package.sh" vm/specific.sh
chmod +x vm/{init,specific.sh}
(cd vm && find . | cpio --quiet -o -H newc | gzip -1) > guest.cpio.gz
timeout 1800 "$QEMU_SYSTEM_X86_64" -accel tcg -machine q35 -cpu max -smp 4 -m 2304 \
  -kernel "$X86_KERNEL" -initrd guest.cpio.gz -append 'console=ttyS0 rdinit=/init panic=-1 loglevel=3' \
  -no-reboot -display none -monitor none -nic none -serial stdio | tee guest.log
python3 - "$here/results.json.gz" guest.log <<'PYTHON'
import gzip
import json
import sys
from pathlib import Path

reference = json.load(gzip.open(sys.argv[1]))
lines = Path(sys.argv[2]).read_text().splitlines()
assert "X86_CHECK_COMPLETE" in lines
for editor in ("cpp", "lean"):
    prefix = f"OFFICIAL {editor} "
    cases = dict(line.removeprefix(prefix).split() for line in lines if line.startswith(prefix))
    assert cases == reference["stock"][editor]["scripts"], (editor, cases)
    assert f"STOCK_END {editor} {reference['stock'][editor]['make_status']}" in lines
    assert f"APPEND_PACKAGE_END {editor} 0" in lines
    i = lines.index(f"ORIGINALS {editor}")
    elected = lines[i+1:i+9]
    if editor == "cpp":
        originals = elected
    else:
        assert originals == elected
PYTHON
