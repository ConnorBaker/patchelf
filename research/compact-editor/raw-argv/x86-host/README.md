# Running the x86-64 editor on raw POSIX names

The selected editor at `dddfd3e8ff7a36963247fffe8920ee9b97792136` built as a Linux x86-64 PIE and ran under QEMU user-mode on AArch64. A clean normal Lake build first reproduced the selected AArch64 binary `a6708e53`. Its 17 generated C translation units and the unmodified `Editor/output.cpp` were then compiled for x86-64 and linked to the official Lean 4.36.0-rc2 x86-64 runtime and Ubuntu x86-64 glibc 2.39. Two cross builds reproduced SHA-256 `9956d8de0827761a2a1320d3f146814fc88743da3bb3c9b7fe742f0ca010bab6`. The Linux interpreter is `/lib64/ld-linux-x86-64.so.2`. The executable contains `editor_run_bytes`, `editor_open_raw` and the x86-64 runtime's `lean::io_wrap_handle(_IO_FILE*)`. [Compiler, headers, archive digests, ELF metadata and runtime symbols](result.json.gz) · [Actual argv and file adapter](../../../../editor/Editor/output.cpp)

| x86-64 operation | Actual result |
|---|---|
| Print dependencies of the executable named with byte `ff` | Exact bytes `libxpick-\xff.so\nlibc.so.6\n`. The sibling named with bytes `ef bf bd` printed `libxtwin.so\nlibc.so.6\n`. |
| Combined print and SET, output name ending in `ff` | Printed the original dependencies, created the raw-named output, and read back the exact ordered dependency list and requested RUNPATH. The other output spelling remained absent. |
| Move the package and run the actual x86-64 client | Direct raw RUNPATH selected provider 37. The UTF-8 replacement spelling selected provider 53. A raw-named response file whose sibling contained the other RUNPATH selected provider 37. |
| Withdraw only the provider whose directory and basename include `ff` | Direct raw and raw-response clients exited 127. The client using the UTF-8 replacement directory continued to return 53. |

The package builds every consumer and provider as ELF64 little-endian EM_X86_64 and checks the machine number. Both the editor and the resulting package run through `qemu-x86_64 -L` with the x86-64 loader and libraries. The experiment covers the selected argv entry, named dependency reader, file-handle adapter, writer and relocated provider on this Linux userspace. Lean elaboration and cross-compilation ran on AArch64. QEMU dispatched the x86-64 instructions and forwarded system calls to the AArch64 kernel. Physical x86 hardware, a native x86 Lake build, other libc implementations and the full suite on x86 remain unmeasured. The selected release ledger remains bound to the AArch64 executable. [Package source](package.py) · [Exact byte streams and process statuses](result.json.gz)

## Reproduction

Use Bash on an Ubuntu host with the matching Lean toolchain on PATH. Set `CLANG`, `LLD` and `QEMU_X86_64` to the installed compiler, linker and emulator. The receipt gives their tested versions and hashes. The shell below reads the 608,393,640-byte release stream once and verifies its published digest. It extracts the selected headers and static libraries into a private tree. The test itself builds its packages in an automatically removed temporary directory. [Lean 4.36.0-rc2 release](https://github.com/leanprover/lean4/releases/tag/v4.36.0-rc2) · [Cross compiler and linker inputs](cross_build.py)

```bash
set -euo pipefail
repo=$(pwd)
tests=$repo/research/compact-editor/raw-argv/x86-host
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
mkdir -p "$work"/{product,sdk,debs,sysroot}
git archive dddfd3e8ff7a36963247fffe8920ee9b97792136 editor | tar xf - -C "$work/product"
(cd "$work/product/editor" && lake build patchelf)
sdk=lean-4.36.0-rc2-linux
mkfifo "$work/hash-input"
sha256sum < "$work/hash-input" > "$work/sha" &
hasher=$!
curl -fsSL "https://github.com/leanprover/lean4/releases/download/v4.36.0-rc2/$sdk.tar.zst" |
  tee "$work/hash-input" | tar --zstd -xf - -C "$work/sdk" "$sdk/include/lean" \
    "$sdk/lib/lean/"{libStd,libInit,libleanrt,libleancpp,libcadical}.a \
    "$sdk/lib/"{libuv,libgmp,libssl,libcrypto,libc++,libc++abi,libunwind}.a
wait "$hasher"
test "$(cut -d' ' -f1 "$work/sha")" = 0a0a3208617e9eab92f1041efa83ad94d405e69d172fb654a62dbfa9fbc5313b
(cd "$work/debs" && apt-get download libc6-{dev-,}amd64-cross linux-libc-dev-amd64-cross \
   libstdc++-13-dev-amd64-cross libgcc-13-dev-amd64-cross)
for pkg in "$work"/debs/*.deb; do dpkg-deb -x "$pkg" "$work/sysroot"; done
python3 -B "$tests/cross_build.py" "$work/product/editor" "$work/sdk/$sdk" "$work/sysroot" \
  "$CLANG" "$LLD" "$work/patchelf-x86_64"
python3 -B "$tests/package.py" "$work/patchelf-x86_64" "$QEMU_X86_64" \
  "$work/sysroot/usr/x86_64-linux-gnu" "$CLANG" "$LLD"
```
