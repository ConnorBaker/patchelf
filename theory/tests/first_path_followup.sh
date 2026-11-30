#!/bin/sh
# Run with the selected editor, upstream patchelf and optionally the broader Lean editor.
set -eu
editor=${1:?expected path to the Lean editor}
upstream=${2:?expected path to upstream patchelf}
src="$(dirname "$0")/../../tests/no-rpath-prebuild/no-rpath-mipsel"
work=$(mktemp -d)
trap 'rm -rf "$work"' 0
ulimit -c 0

expect_line() {
    expected=$1
    shift
    "$@" > "$work/stdout"
    printf '%s\n' "$expected" | cmp - "$work/stdout"
}

path=/foo:/bar:/xxxxxxxxxxxxxxx
expect_line '' "$upstream" --print-rpath "$src"
"$editor" --set-rpath "$path" --output "$work/first" "$src"
expect_line '' "$editor" --print-rpath --set-rpath "$path" --output "$work/printed" "$src"
cmp "$work/first" "$work/printed"
expect_line "$path" "$upstream" --print-rpath "$work/first"

for file in "$src" "$work/first"; do
    cp "$file" "$work/next"
    expect_line libc.so.6 "$upstream" --print-needed "$work/next"
    "$upstream" --replace-needed libc.so.6 libc.so.7 "$work/next"
    expect_line libc.so.7 "$upstream" --print-needed "$work/next"
done

if [ "$#" -ge 3 ]; then
    i386="${src%/*}/no-rpath-i386"
    "$editor" --set-rpath libc.so.6 --output "$work/i386-first" "$i386"
    expect_line libc.so.6 "$3" --print-rpath --set-rpath /q --output "$work/i386-next" "$work/i386-first"
    expect_line /q "$upstream" --print-rpath "$work/i386-next"
    for file in "$work/i386-first" "$work/i386-next"; do
        expect_line libc.so.6 "$upstream" --print-needed "$file"
    done
    if "$i386" > "$work/hello" 2>/dev/null; then
        for file in "$work/i386-first" "$work/i386-next"; do
            "$file" > "$work/stdout"
            cmp "$work/hello" "$work/stdout"
        done
    fi
fi
