#!/bin/sh
# GNU AArch64, glibc. Optional inputs are case12 executables with their original
# dependencies accessible via LD_LIBRARY_PATH or the ELF search path.
# gold-needed-hash.py builds the stock input. The copy's two RTTI pointers
# themselves require provider relocations. The CPU ABI describes that ordering:
# https://github.com/ARM-software/abi-aa/blob/2025Q1/aaelf64/aaelf64.rst#dynamic-relocations
# glibc copies min(provider size, destination size). The shorter provider leaves
# the requester's previous suffix intact; a longer provider exceeds ABI capacity.
# https://github.com/bminor/glibc/blob/glibc-2.39/sysdeps/aarch64/dl-machine.h#L210-L227
set -eu
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
export LC_ALL=C
cat > "$work/watch.c" <<'C'
#define _GNU_SOURCE
#include <dlfcn.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
__attribute__((constructor)) static void observe(void) {
    uintptr_t *dst=(void *)strtoull(getenv("COPY_VA"), NULL, 0);
    void *h=dlopen("libstdc++.so.6", RTLD_NOW|RTLD_NOLOAD);
    uintptr_t *src=h ? dlvsym(h,"_ZTIi","CXXABI_1.3") : NULL;
    if (!src || src==dst || memcmp(src,dst,16) || !dst[0] || !dst[1]
        || strcmp((char *)dst[1],"i")) _Exit(94);
    fputs("distinct provider, both relocated RTTI words equal, name i\n",stderr);
}
C
cc -shared -fPIC "$work/watch.c" -ldl -o "$work/watch.so"
for app do
    va=$(readelf -Wr "$app" | awk '$3=="R_AARCH64_COPY" && $5=="_ZTIi@CXXABI_1.3" { print "0x"$1 }')
    test -n "$va"
    (unset LD_BIND_NOW; LD_PRELOAD="$work/watch.so" COPY_VA="$va" "$app")
    LD_BIND_NOW=1 LD_PRELOAD="$work/watch.so" COPY_VA="$va" "$app"
done
cd "$work"
printf '%s\n' 'unsigned char payload[WIDTH]={[0]=17,[WIDTH-1]=77};' > provider.c
printf '%s\n' 'COPY_1 { global: payload; local: *; };' > versions
for n in 4 16 24; do
    mkdir "$n"
    cc -shared -fPIC -DWIDTH="$n" provider.c -Wl,--version-script=versions,-soname,libcopytest.so -o "$n/libcopytest.so"
done
cat > client.c <<'C'
#include <stdio.h>
extern unsigned char payload[16];
int main(void) { for (int i=0; i<16; ++i) printf("%02x",payload[i]); puts(""); }
C
printf '%s\n' 'SECTIONS { .copy_storage : { BYTE(0) *(.dynbss) } } INSERT BEFORE .data;' > backing.ld
cc -fno-pic -no-pie client.c -L16 -lcopytest -o bss
cc -fno-pic -no-pie client.c -L16 -lcopytest -Wl,-T,backing.ld -o backed
# Set exactly the copy object's 16 original file bytes via its linked section.
set -- $(objdump -h backed | awk '$2==".copy_storage" { print "0x"$4,"0x"$6 }')
dest=$(readelf -Wr backed | awk '$3=="R_AARCH64_COPY" && $5=="payload@COPY_1" { print "0x"$1 }')
test -n "$dest"
readelf -Wr bss | grep -q 'R_AARCH64_COPY.*payload@COPY_1'
python3 -c 'import sys; f=open("backed","r+b"); f.seek(int(sys.argv[1])); f.write(bytes(range(160,176)))' "$((dest-$1+$2))"
for app in bss backed; do
    short=1100004d000000000000000000000000
    if test "$app" = backed; then short=1100004da4a5a6a7a8a9aaabacadaeaf; fi
    test "$(LD_LIBRARY_PATH=4 ./"$app")" = "$short"
    test "$(LD_LIBRARY_PATH=16 ./"$app")" = 1100000000000000000000000000004d
    test "$(LD_LIBRARY_PATH=24 ./"$app")" = 11000000000000000000000000000000
done
echo 'Both 16-byte requesters passed with 4-, 16- and 24-byte versioned providers.'
