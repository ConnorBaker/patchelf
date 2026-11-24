#!/usr/bin/env bash
# Prepare the executable guest, genuine distro runtime and independent libunwind observer.
set -eu
here=$(dirname "$(realpath "$0")"); qemu=$(realpath "$1"); mkdir -p "$2"; cd "$2"
mkdir -p x86 root
while read -r hash url; do
    pkg=${url##*/}
    if ! test -f "$pkg"; then curl -fsSL --max-time 45 "$url" -o "$pkg"; fi
    echo "$hash  $pkg" | sha256sum -c - >/dev/null
    case "$pkg" in
        *.rpm) bsdtar -xf "$pkg" -C x86 ;;
        *_ia64.deb) dpkg-deb -x "$pkg" root ;;
        *.deb) dpkg-deb -x "$pkg" x86 ;;
    esac
done < "$here/packages.sha256"
host() {
    local bin=$1; shift
    "$qemu" x86/usr/lib64/ld-linux-x86-64.so.2 --library-path "$PWD/x86/usr/lib64:$PWD/x86/usr/lib/x86_64-linux-gnu" "x86/usr/bin/$bin" "$@"
}
host ia64-linux-gnu-as -o witness.o "$here/entry.s"
host ia64-linux-gnu-ld.bfd -z now -z noexecstack -shared -init observe -o root/lib/observer.so \
    witness.o root/usr/lib/libunwind.so.7 root/lib/libc.so.6.1
host ia64-linux-gnu-as -o static.o "$here/static.s"
host ia64-linux-gnu-ld.bfd -z noexecstack -static -o once static.o
