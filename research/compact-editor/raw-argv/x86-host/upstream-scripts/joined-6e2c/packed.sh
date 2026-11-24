#!/bin/bash
set -eu
cd /distribution
for fixture in main-no-pie main-no-pie-rpath libfoo.so libbar.so; do
    printf 'FIXTURE64 %s ' "$fixture"
    base64 -w0 "/tests/$fixture"
    printf '\n'
done
root=/tmp/packed-first-name
mkdir -p "$root/lib"
gcc-13 -fPIC -c request.c -o "$root/request.o"
ld.bfd -shared --build-id=none --spare-dynamic-tags=1 --no-as-needed "$root/request.o" libz.so.1.3 -o "$root/source.so"
cp libz.so.1.3 "$root/lib/libz.so.1"
echo PACKED_START
sha256sum "$root/source.so"
readelf -SW "$root/source.so" | grep ' \.dynamic '
readelf -dW "$root/source.so"
for name in cpp lean; do
    ed=/src/$name
    for flag in bare keep; do
        opts=()
        if test "$flag" = keep; then opts+=(--no-clobber-old-sections); fi
        dest="$root/$name-$flag.so"
        "$ed" "${opts[@]}" --set-rpath '$ORIGIN/lib' --no-default-lib --output "$dest" "$root/source.so"
        "$ed" "${opts[@]}" --print-rpath --no-default-lib --set-rpath '$ORIGIN/lib' --output "$dest.print" "$root/source.so" > "$root/printed"
        printf '\n' > "$root/empty-line"
        cmp "$root/empty-line" "$root/printed"
        cmp "$dest" "$dest.print"
        test "$("$ed" --print-rpath "$dest")" = '$ORIGIN/lib'
        readelf -dW "$dest" | grep '(FLAGS_1).*NODEFLIB'
        /tmp/property-packages/observe "$dest" packageVersion > "$root/provider"
        grep -F "provider 1.3 $root/lib/libz.so.1" "$root/provider"
        mv "$root/lib/libz.so.1" "$root/lib/withdrawn"
        ! /tmp/property-packages/observe "$dest" packageVersion 2>"$root/error"
        grep -F libz.so.1 "$root/error"
        mv "$root/lib/withdrawn" "$root/lib/libz.so.1"
        echo "PACKED_CASE $name $flag $(sha256sum "$dest" | cut -d' ' -f1)"
    done
done
echo PACKED_COMPLETE
