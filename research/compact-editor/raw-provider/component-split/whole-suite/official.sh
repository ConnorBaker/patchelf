#!/bin/sh
# The fourth argument names a new directory for the test logs.
set -eu
repo=$(realpath "$1")
base=$(realpath "$2")
candidate=$(realpath "$3")
mkdir "$4"
logs=$(realpath "$4")
here=$(dirname "$(realpath "$0")")
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
export SEED=2085591 LC_ALL=C PATH=/usr/bin:/bin
git -C "$repo" archive 2b4b49d36b62690860414dd127f567be4f1f3208 > "$tmp/upstream.tar"
mkdir "$tmp/src"
cd "$tmp/src"
tar xf "$tmp/upstream.tar"
./bootstrap.sh && ./configure && make -j4
cp src/patchelf "$tmp/cpp"
printf 'originals: $(check_PROGRAMS) $(check_DATA) $(check_SCRIPTS)\n' > "$tmp/fixtures.mk"
make -C tests -j4 -f Makefile -f "$tmp/fixtures.mk" originals
tar cf "$tmp/pristine.tar" tests
for role in cpp selected candidate; do
    case $role in cpp) binary="$tmp/cpp";; selected) binary="$base";; candidate) binary="$candidate";; esac
    cp "$binary" src/patchelf
    status=0
    make -j1 check > "$logs/$role.log" 2>&1 || status=$?
    cmp "$binary" src/patchelf
    printf '%s\n' "$status" > "$logs/$role.status"
    cp tests/property-rewrite.sh.log "$logs/$role-property.log"
    rm -r tests
    tar xf "$tmp/pristine.tar"
done
mkdir "$tmp/paired"
cd "$tmp/paired"
PATCHELF="$here/../paired.py" PATCHELF_SPLIT_TOOLS="$base:$candidate" "$tmp/src/tests/property-rewrite.sh" > "$logs/paired.log" 2>&1
cp matched.jsonl "$logs/"
