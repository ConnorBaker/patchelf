#!/bin/sh
# Run after replay.py. SDK root and output are its --lean parent/parent and --output.
set -eu
sdk=$(realpath "$1")
out=$(realpath "$2")
here=$(dirname "$(realpath "$0")")
for variant in original derived; do
    cc -Werror -O3 -ffunction-sections -fdata-sections -Wl,--gc-sections \
        -I"$sdk/include" "$here/equality-loop.c" "$out/$variant/Basic.c" \
        -L"$sdk/lib/lean" -Wl,-rpath,"$sdk/lib/lean" -lleanshared -o "$out/$variant/equality-loop"
done
for variant in original derived derived original original derived; do
    for mode in matrix equal; do
        result=$("$out/$variant/equality-loop" "$mode")
        echo "$variant $mode $result"
    done
done
