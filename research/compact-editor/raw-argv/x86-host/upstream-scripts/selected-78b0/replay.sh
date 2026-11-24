#!/bin/bash
# Rebuild the selected and two earlier x86 ELF editors, one C++ cross build and the scoped package clients.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
repo=$(git -C "$here" rev-parse --show-toplevel)
output=$(realpath -m "${1:?output JSON path}")
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
mkdir -p "$work"/{debs,sysroot,product,cpp,libc,gzip,sdk}
clang=${CLANG:-/nix/store/7hgmf9803x12fpiv66bsb9zxky23c00y-clang-22.1.8/bin/clang}
lld=${LLD:-/nix/store/6i3iq0f0rmqjv0pav50hb17y2k4bjbsc-lld-22.1.8/bin/ld.lld}
qemu=${QEMU_X86_64:-/nix/store/dnd50y1z3ca27j5h5yzb4hdy2z1ilgl1-qemu-for-vm-tests-11.1.2/bin/qemu-x86_64}
sdk=lean-4.36.0-rc2-linux
cd "$work/debs"
if [ -n "${DEBS:-}" ]; then
    cp "$DEBS"/*.deb .
else
    apt-get download binutils-x86-64-linux-gnu libc6-{dev-,}amd64-cross linux-libc-dev-amd64-cross \
      libstdc++-13-dev-amd64-cross libgcc-13-dev-amd64-cross gcc-13-x86-64-linux-gnu cpp-13-x86-64-linux-gnu \
      g++-13-x86-64-linux-gnu libgcc-s1-amd64-cross libstdc++6-amd64-cross
    curl -fsSLo gzip.deb https://archive.ubuntu.com/ubuntu/pool/main/g/gzip/gzip_1.12-1ubuntu3.2_amd64.deb
    curl -fsSLo libc.deb https://archive.ubuntu.com/ubuntu/pool/main/g/glibc/libc6_2.39-0ubuntu8.12_amd64.deb
fi
python3 - "$here/results.json.gz" <<'PY'
import gzip, hashlib, json, sys
from pathlib import Path
wanted = {v['sha256'] for v in json.load(gzip.open(sys.argv[1]))['x86_toolchain_packages'].values()}
assert wanted == {hashlib.sha256(f.read_bytes()).hexdigest() for f in Path.cwd().glob('*.deb')}
PY
for pkg in *.deb; do
    case "$pkg" in gzip.deb) dest=gzip;; libc.deb) dest=libc;; *) dest=sysroot;; esac
    dpkg-deb -x "$pkg" "$work/$dest"
done
ln -s usr/lib "$work/libc/lib"
ln -s usr/lib64 "$work/libc/lib64"
cd "$work"
mkfifo hash-stream
sha256sum < hash-stream > sdk.digest &
hasher=$!
if [ -n "${SDK_ASSET:-}" ]; then cat "$SDK_ASSET"; else
    curl -fsSL "https://github.com/leanprover/lean4/releases/download/v4.36.0-rc2/$sdk.tar.zst"
fi | tee hash-stream | tar --zstd -xf - -C sdk "$sdk/include/lean" \
    "$sdk/lib/lean/"{libStd,libInit,libleanrt,libleancpp,libcadical}.a \
    "$sdk/lib/"{libuv,libgmp,libssl,libcrypto,libc++,libc++abi,libunwind}.a
wait "$hasher"
test "$(cut -d' ' -f1 sdk.digest)" = 0a0a3208617e9eab92f1041efa83ad94d405e69d172fb654a62dbfa9fbc5313b
for ref in 78b0b97facd9d0bc983b895e70ba3f2650751417 893699da6315bca3a80541d4666bdade053f5b90 6e2c9c9f83f2262b1441191a0618f1922251935f; do
    dir=${ref:0:9}; native=$dir.native
    if [ "$dir" = 78b0b97fa ]; then dir=product; native=editor.x86; fi
    mkdir -p "$dir"
    git -C "$repo" archive "$ref" editor | tar -xf - -C "$dir"
    (cd "$dir/editor" && lake build patchelf)
    python3 -B "$here/../../cross_build.py" "$work/$dir/editor" "$work/sdk/$sdk" "$work/sysroot" "$clang" "$lld" "$work/$native"
done
git -C "$repo" archive 2b4b49d36b62690860414dd127f567be4f1f3208 src tests/shared-rpath.c tests/shared-rpath.sh tests/Makefile.am | tar xf - -C cpp
(cd cpp && PATH="$work/sysroot/usr/bin:$PATH" LD_LIBRARY_PATH="$work/sysroot/usr/lib/aarch64-linux-gnu" \
    x86_64-linux-gnu-g++-13 --sysroot="$work/sysroot" -O2 -std=c++17 -D_FILE_OFFSET_BITS=64 \
    '-DPACKAGE_STRING="patchelf 0.19.3"' -static-libstdc++ -static-libgcc src/patchelf.cc -o "$work/cpp.x86")
python3 -B "$here/package.py" "$work" "$work/cases" "$qemu" > "$output"
