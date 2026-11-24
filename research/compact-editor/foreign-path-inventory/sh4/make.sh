#!/usr/bin/env bash
# Run in the private replay working directory. $1 contains the extracted tools.
set -eu
here=$(realpath "$(dirname "$0")")
p=$1/usr; u=$p/sh4-linux-gnu/lib; gcc=$p/lib/gcc-cross/sh4-linux-gnu/13
export LD_LIBRARY_PATH=$p/lib/aarch64-linux-gnu
cc1=$p/libexec/gcc-cross/sh4-linux-gnu/13/cc1; as=$p/bin/sh4-linux-gnu-as; ld=$p/bin/sh4-linux-gnu-ld
cp "$here"/{app.c,lib.c,observed.c} .
"$cc1" -quiet -O2 -fPIC app.c -o app.s
"$as" app.s -o app.o; "$as" --isa=sh4 app.s -o tagged.o
"$cc1" -quiet -fPIC -O2 observed.c -o observed.s; "$as" observed.s -o observed.o
"$ld" -shared observed.o -o observer.so
for n in 13 31; do
  mkdir -p "v$n"
  "$cc1" -quiet -O2 -fPIC -DBIAS="$n" lib.c -o lib.s; "$as" lib.s -o lib.o
  "$ld" -shared -soname libpackage.so lib.o -o "v$n/libpackage.so"
done
for pair in independent:app tagged:tagged; do
  "$ld" -o "${pair%:*}" --hash-style=gnu -dynamic-linker /lib/ld-linux.so.2 "$u/crt1.o" "$u/crti.o" "$gcc/crtbegin.o" "${pair#*:}.o" -Lv13 -lpackage "$u/libc.so.6" "$u/libc_nonshared.a" --as-needed "$u/ld-linux.so.2" "$gcc/crtend.o" "$u/crtn.o"
done
