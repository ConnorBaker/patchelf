#!/usr/bin/env bash
# Usage: bash replay.sh EXTRACTED_UBUNTU_TOOLS SELECTED_934a ALPHA_CANDIDATE PINNED_CPP
set -euo pipefail
here=$(realpath "$(dirname "$0")")
tools=$(realpath "$1"); selected=$(realpath "$2"); candidate=$(realpath "$3"); cpp=$(realpath "$4")
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cd "$work"
export LC_ALL=C
digest() { sha256sum "$1" | cut -d " " -f1; }
test "$(digest "$selected")" = 208b90acb9236319d60e2d6b4a8709e84b9d8fbbb8f67c3ca720b420bbad6b71
test "$(digest "$candidate")" = 1003e2c8e33eec8597e09658ca26dc097b3283d629b5b223c14125d6c7fefba4
test "$(digest "$tools/usr/bin/qemu-alpha")" = 857664b47351f0b39626e841af01343f744bbbafa40bd315139eb833e9252e86
guestroot=$work/root; mkdir -p "$guestroot"/{lib,foo}
u=$tools/usr/alpha-linux-gnu; gcc=$tools/usr/lib/gcc-cross/alpha-linux-gnu/13
cc1=$tools/usr/libexec/gcc-cross/alpha-linux-gnu/13/cc1
as=$tools/usr/bin/alpha-linux-gnu-as; ld=$tools/usr/bin/alpha-linux-gnu-ld
cp "$here"/watch.c watch.c; cp "$here"/package.c hello.c
(
  export LD_LIBRARY_PATH="$tools/usr/lib/aarch64-linux-gnu"
  "$cc1" -quiet -O2 -fPIC watch.c -o watch.s; "$as" watch.s -o watch.o
  "$ld" -shared watch.o -o watch.so
  "$cc1" -quiet -O2 hello.c -o hello.s; "$as" hello.s -o hello.o
  "$ld" -o independent --hash-style=gnu -dynamic-linker /lib/ld-linux.so.2 "$u/lib/crt1.o" "$u/lib/crti.o" "$gcc/crtbegin.o" hello.o "$u/lib/libc.so.6.1" "$u/lib/libc_nonshared.a" "$u/lib/ld-linux.so.2" "$gcc/crtend.o" "$u/lib/crtn.o"
)
cp "$u/lib/ld-linux.so.2" watch.so "$guestroot/lib/"
ln -s ld-linux.so.2 "$guestroot/lib/ld-linux-aarch64.so.1"
cp "$u/lib/libc.so.6.1" "$guestroot/foo/"
guest() { env -i PATH="$PATH" LC_ALL=C "$tools/usr/bin/qemu-alpha" -L "$guestroot" "$@"; }
sha256sum watch.so independent
python3 "$here/layouts.py" "$work"
request=(--set-interpreter /lib/ld-linux-aarch64.so.1 --set-rpath /foo:/bar:/xxxxxxxxxxxxxxx)
for f in alpha ia64; do
  echo sentinel >dest
  if "$selected" --page-size 4096 --print-interpreter --print-rpath "${request[@]}" --output dest "$f" >log 2>err; then exit 1; fi
  grep -qx 'patchelf: uninspected interpreter memory readers' err
  test "$(cat dest)" = sentinel
  "$selected" --print-interpreter "$f" | cmp - log
done
if "$candidate" --page-size 4096 "${request[@]}" --output dest ia64 2>err; then exit 1; fi
grep -qx 'patchelf: uninspected interpreter memory readers' err
test "$(cat dest)" = sentinel
if "$candidate" --set-rpath /foo --output dest "$u/lib/libc.so.6.1" 2>err; then exit 1; fi
grep -qx 'patchelf: unsupported ELF relocation ABI' err
test "$(cat dest)" = sentinel
for f in alpha independent powerpc mips mipsel; do
  for page in 4096 8192 default; do
    args=(); if [[ $page != default ]]; then args=(--page-size "$page"); fi
    out=$f.$page
    "$candidate" "${args[@]}" "${request[@]}" --output "$out" "$f"
    "$candidate" "${args[@]}" --print-rpath --print-interpreter "${request[@]}" --output printed "$f" >log
    { "$candidate" --print-interpreter "$f"; echo; } | cmp - log
    cmp printed "$out"
    test "$("$candidate" --print-rpath "$out")" = /foo:/bar:/xxxxxxxxxxxxxxx
    test "$("$candidate" --print-interpreter "$out")" = /lib/ld-linux-aarch64.so.1
    sha256sum "$out"
  done
done
python3 - "$here" <<'PY'
from pathlib import Path
import sys
sys.dont_write_bytecode=True
sys.path.insert(0,str(Path(sys.argv[1]).parent/"active-storage"))
from terminal_eof import ELF,PAGES
for name in ("alpha","independent"):
    st=Path(name+".4096").read_bytes()
    old,edited=ELF(Path(name).read_bytes()),ELF(st)
    before,after=old.inspect(),edited.inspect()
    assert all(before[k]==after[k] for k in ("phdr","dynamic","symtab","needed","symbols"))
    assert old.ph==edited.ph and len(old.ps)==len(edited.ps) and len(st)==len(old.b)
    assert [p[-1] for p in edited.ps if p[0]==1]==[65536,65536]
    assert edited.rows(edited.body(".dynamic"))[-1]==(29,len(old.body(".dynstr")))
    for key in (".got",".plt",".rela.plt"):
        s=old.named[key]
        for page in PAGES: assert old.mapped(s[3],s[5],page)==edited.mapped(s[3],s[5],page)
    assert all(Path(name+"."+page).read_bytes()==st for page in ("8192","default"))
PY
guest -E LD_SHOW_AUXV=1 -E LD_LIBRARY_PATH=/foo alpha | grep '^AT_PAGESZ:.*8192'
for f in alpha independent; do
  if guest "$f" >log 2>err; then exit 1; else test "$?" -eq 127; fi
  grep -q 'libc.so.6.1' err
done
for page in 4096 8192 65536; do
  "$cpp" --page-size "$page" "${request[@]}" --output cpp.out alpha
  test "$("$cpp" --print-rpath cpp.out)" = /foo:/bar:/xxxxxxxxxxxxxxx
  if [[ $page == 4096 ]]; then
    if guest cpp.out >log 2>err; then exit 1; fi
    grep -q 'Error mapping file: Invalid argument' err; echo 'cpp 4096 EINVAL'
  else
    test "$(guest cpp.out)" = 'Hello world'; echo "cpp $page OK"
  fi
done
for f in alpha alpha.4096 alpha-front alpha-terminal independent independent.4096; do
  for mode in lazy eager; do
    args=()
    if [[ $mode == eager ]]; then args+=(-E LD_BIND_NOW=1); fi
    if [[ $f == alpha || $f == independent ]]; then args+=(-E LD_LIBRARY_PATH=/foo); fi
    expect='Hello world'; if [[ $f == independent* ]]; then expect='Alpha package'; fi
    test "$(guest "${args[@]}" "$f")" = "$expect"
    if [[ $f == alpha* ]]; then
      ready=1; if [[ $f == alpha-front ]]; then ready=0; fi
      state='hooks=11 puts=1'; if [[ $mode == eager ]]; then state='hooks=00 puts=0'; fi
      printf '%s debug=%d\n%s\n' "$state" "$ready" "$expect" >wanted
      guest "${args[@]}" -E LD_PRELOAD=/lib/watch.so "$f" >got; cmp got wanted
      printf '%s %s %s debug=%d\n' "$f" "$mode" "$state" "$ready"
    else
      printf '%s %s %s\n' "$f" "$mode" "$expect"
    fi
  done
done
