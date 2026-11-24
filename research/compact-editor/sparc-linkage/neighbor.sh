#!/usr/bin/env bash
# Run with the extracted Ubuntu GNU cross toolchain root and an empty output directory.
set -eu
root=$(realpath "$1")
pkg=$(realpath -m "$2")
mkdir -p "$pkg"/{old,new}
work=$(mktemp -d)
trap 'rm -r "$work"' EXIT
cd "$work"
export LD_LIBRARY_PATH="$root/usr/lib/aarch64-linux-gnu"
cc="$root/usr/bin/sparc64-linux-gnu-gcc-13"
tools="$root/usr/sparc64-linux-gnu/bin"
libs="$root/usr/sparc64-linux-gnu/lib32"
flags=(-B"$tools/" -m32 -mcpu=v9 -O2)
echo 'int answer(void) { return VALUE; }' > provider.c
for spec in old:37 new:53; do
    "$cc" "${flags[@]}" -fPIC -DVALUE="${spec#*:}" -c provider.c -o provider.o
    "$tools/ld" -m elf32_sparc -shared -soname libanswer.so -o "$pkg/${spec%:*}/libanswer.so" provider.o
done
for target in v8 app; do
    echo 'extern int answer(void);' > main.c
    if [[ $target == app ]]; then
        echo 'unsigned long long scale(unsigned long long n, unsigned long long m) { return n * m; }' >> main.c
    fi
    echo 'int main(void) { return answer(); }' >> main.c
    "$cc" "${flags[@]}" -mv8plus -fno-pie -c main.c -o main.o
    "$tools/ld" -m elf32_sparc -rpath-link "$libs" -dynamic-linker /lib/ld-linux.so.2 --enable-new-dtags \
        -rpath '$ORIGIN/old' -o "$pkg/$target" "$libs/crt1.o" "$libs/crti.o" main.o \
        -L"$pkg/old" -lanswer "$libs/libc.so.6" "$libs/libc_nonshared.a" "$libs/crtn.o"
done
