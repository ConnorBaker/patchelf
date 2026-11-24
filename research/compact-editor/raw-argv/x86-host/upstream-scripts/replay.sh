#!/usr/bin/env bash
# Host prepares the two x86-64 editors; the x86 Linux guest builds all test programs.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
repo=$(git -C "$here" rev-parse --show-toplevel)
: "${UPSTREAM_REPO:=$repo/../patchelf}"
: "${X86_SDK:?}" "${CROSS_ROOT:?}" "${GUEST_DEBS:?}" "${CLANG:?}" "${LLD:?}"
: "${X86_KERNEL:?}" "${QEMU_SYSTEM_X86_64:?}" "${X86_STATIC_BUSYBOX:?}"
work=$(mktemp -d)
trap 'chmod -R u+w "$work"; rm -r -- "$work"' EXIT
cd "$work"
mkdir -p product src vm/usr/bin vm/src vm/tests vm/{tmp,sbin,dev,sys,proc}
git -C "$repo" archive a7b8573cc3bb3e72585e1ce06b0486a1eea4fb6c editor | tar -xf - -C product
git -C "$UPSTREAM_REPO" archive 2b4b49d36b62690860414dd127f567be4f1f3208 | tar -xf -
(cd product/editor && lake build patchelf)
python3 -B "$here/../cross_build.py" "$work/product/editor" "$X86_SDK" "$CROSS_ROOT" "$CLANG" "$LLD" "$work/vm/src/lean"
(
  export PATH="$CROSS_ROOT/usr/bin:$PATH" LD_LIBRARY_PATH="$CROSS_ROOT/usr/lib/aarch64-linux-gnu"
  ./bootstrap.sh
  CC="$CROSS_ROOT/usr/bin/x86_64-linux-gnu-gcc-13 --sysroot=$CROSS_ROOT" \
  CXX="$CROSS_ROOT/usr/bin/x86_64-linux-gnu-g++-13 --sysroot=$CROSS_ROOT" ./configure --host=x86_64-linux-gnu
  make -C src -j4
)
cp src/patchelf vm/src/cpp
for pkg in "$GUEST_DEBS"/*.deb; do dpkg-deb -x "$pkg" vm; done
ln -s usr/bin vm/bin; ln -s usr/lib vm/lib; ln -s usr/lib64 vm/lib64
cp "$X86_STATIC_BUSYBOX" vm/usr/bin/busybox; ln -s busybox vm/usr/bin/sh
cp tests/{Makefile,Makefile.am,Makefile.in,*.c,notes-after-interp.ld,executable-header-rewrite.sh,executable-page-growth.sh,header-load-pht-growth.sh,short-first-segment.sh,strip-gap-rewrite.sh} vm/tests
cp -r tests/.deps vm/tests
cp config.status aclocal.m4 configure configure.ac vm
cp -a m4 build-aux vm/
cp "$here/guest.sh" vm/init; chmod +x vm/init
(cd vm && find . | cpio --quiet -o -H newc | gzip -1) > vm.cpio.gz
timeout 600 "$QEMU_SYSTEM_X86_64" -accel tcg -machine q35 -cpu max -smp 2 -m 1536 \
  -kernel "$X86_KERNEL" -initrd vm.cpio.gz -append 'console=ttyS0 rdinit=/init panic=-1 loglevel=3' \
  -no-reboot -display none -monitor none -nic none -serial stdio | tee guest.log
grep -q X86_CHECK_COMPLETE guest.log
python3 - guest.log <<'PY'
from pathlib import Path
import re, sys
s = Path(sys.argv[1]).read_text()
names = ['executable-header-rewrite', 'executable-page-growth', 'header-load-pht-growth', 'short-first-segment', 'strip-gap-rewrite']
outcomes = re.findall(r'^RESULT (\S+) (\S+) (\d+)$', s, re.M)
assert outcomes == [(ed, n, str(v)) for ed, results in [('cpp', [0,0,0,77,0]), ('lean', [0,1,0,77,1])] for n,v in zip(names,results)], outcomes
for ed in ('cpp','lean'):
    after = s.split(f'MOVED {ed}\n', 1)[1]
    assert after.startswith('PACKAGE_EDIT 0\n') and re.findall(r'^STATUS (\d+)$', after, re.M)[:2] == ['46','127']
for page in ('8192','65536'):
    a,b = re.search(rf'^INPUT_ORIGINS {page} (\d+) (\d+)$', s, re.M).groups()
    assert a != b and re.search(rf'^UPSTREAM_STRIPPED {page} 0\nNEW_PATH 0\nPRINT_PARITY 0\nHello World\nThis is foo\(\)!\nThis is bar\(\)!\nResult is 46\nSTATUS 46$', s, re.M)
PY
