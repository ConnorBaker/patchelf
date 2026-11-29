#!/bin/sh
# Run with the Lean path editor and the upstream patchelf from this checkout.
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
