#!/bin/sh -eu
# MODE SDK_BIN LINKER HOST_LINKER_LIBS I386_PREFIX GENERIC_HEADERS OUTPUT
# MODE is gnu or lld. Sources are the unchanged pinned upstream files beside us.
mode=$1; sdk=$2; linker=$3; hostlibs=$4; prefix=$5; generic=$6; out=$7
src=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
mkdir -p "$out"
out=$(CDPATH= cd -- "$out" && pwd)
lib=$prefix/usr/i686-linux-gnu/lib
inc=$prefix/usr/i686-linux-gnu/include
cc() {
    LD_LIBRARY_PATH=$hostlibs "$sdk/clang" --target=i386-linux-gnu \
        --sysroot="$prefix" --ld-path="$linker" -isystem "$inc" \
        -isystem "$generic" -nostdlib "$@"
}
cc -shared -fPIC -Wl,--disable-new-dtags -L"$lib" "$src/bar.c" \
    -Wl,-rpath,"$out/no-such-path" -lc -o "$out/libbar.so"
cc -shared -fPIC -Wl,--disable-new-dtags -L"$lib" "$src/foo.c" \
    -L"$out" -Wl,--no-as-needed -lbar -lc -o "$out/libfoo.so"
case $mode in
    gnu) base=-Wl,-Ttext-segment=0x8000000 ;;
    lld) base=-Wl,--image-base=0x8000000 ;;
    *) exit 2 ;;
esac
for page in 0x1000 0x200000; do
    name=ordinary
    [ "$page" != 0x200000 ] || name=large
    cc -fno-pie -no-pie "$base" -Wl,--disable-new-dtags \
        -Wl,-rpath-link="$out" -L"$out" -Wl,-z,max-page-size="$page" \
        -Wl,--dynamic-linker,/lib/ld-linux.so.2 "$lib/crt1.o" "$lib/crti.o" \
        "$src/simple.c" -L"$lib" -lc "$lib/crtn.o" -o "$out/$name"
done
