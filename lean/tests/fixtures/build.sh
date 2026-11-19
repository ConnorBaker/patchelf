#!/bin/sh -e
# Build a dynamically linked GNU-hash fixture for cases 50–52.
# Linux callers can use their native compiler. Other hosts can supply a
# Linux-targeting compiler when they only need to inspect the file.
cd "$(dirname "$0")"
output=${1:-hello}
if [ -n "${CC:-}" ]; then
  compiler=$CC
elif [ "$(uname -s)" = Linux ]; then
  compiler=cc
elif command -v x86_64-linux-gcc >/dev/null; then
  compiler=x86_64-linux-gcc
else
  compiler=x86_64-unknown-linux-gnu-gcc
fi
"$compiler" -Wl,--hash-style=gnu -o "$output" hello.c
