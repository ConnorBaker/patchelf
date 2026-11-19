#!/bin/sh -eu
# Build a pinned C reference and native upstream fixtures in a new directory.
repo=$(cd "$1" && pwd)
mkdir "$2"
root=$(cd "$2" && pwd)
revision=2b4b49d36b62690860414dd127f567be4f1f3208
mkdir "$root/up" "$root/build"
git -C "$repo" archive "$revision" >"$root/source.tar"
tar -xf "$root/source.tar" -C "$root/up"
(cd "$root/up" && sh bootstrap.sh)
cd "$root/build"
"$root/up/configure"
make -C src -j4 patchelf
mv src/patchelf "$root/reference-patchelf"
make -C tests -j4 check-TESTS TESTS=
