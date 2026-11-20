#!/usr/bin/env bash
set -eu
here=$(cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
"$1/clang" --target=i386-linux-gnu -c "$here/start.s" -o "$tmp/start.o"
"$1/ld.lld" -m elf_i386 -T "$here/start.ld" -o "$tmp/program" "$tmp/start.o"
cp "$tmp/program" "$tmp/changed"
printf '\053' | dd of="$tmp/changed" bs=1 seek=4102 count=1 conv=notrunc status=none
for f in program changed; do
  rc=0
  "$2" "$tmp/$f" || rc=$?
  [[ $f == program && $rc == 42 || $f == changed && $rc == 43 ]]
  echo "$f guest exit $rc"
done
shift 2
for cli in "$@"; do
  "$cli" --set-os-abi linux --output "$tmp/out" "$tmp/program"
  for op in set remove; do
    if [[ $op == set ]]; then opt=(--set-rpath /lib); else opt=(--remove-rpath); fi
    rc=0
    "$cli" "${opt[@]}" --output "$tmp/out" "$tmp/program" 2>"$tmp/err" || rc=$?
    [[ $rc == 1 ]]
    grep -Fxq "patchelf: cannot find section '.dynamic'" "$tmp/err"
  done
done
