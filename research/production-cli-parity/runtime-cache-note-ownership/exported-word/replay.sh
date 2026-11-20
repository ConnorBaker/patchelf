#!/usr/bin/env bash
set -eu
ulimit -c 0
here=$(cd "$(dirname "$0")" && pwd)
: "${F676:?path to frozen f676 native}" "${CPP:?path to pinned C++}" "${CACHE_LOADER:?patched loader build/elf/ld.so}" "${LEAN_PATH:?acf1 whole artifact directory}"
sdk=${LEAN:-lean}
work=$(mktemp -d "${TMPDIR:-/tmp}/note-roles-XXXXXXXX")
echo "$work"
cd "$work"
mkdir donor x y
tar -xzf "$here/fixtures.tar.gz" -C donor
cp donor/default/libdependency.so x
cp donor/override/libdependency.so y
nix-store --add "$work/x" >storepath
nix-store --add "$work/y" >overridepath
P=$(cat storepath)
cp "$here/Apps.lean" .
export LEAN_PATH="$work:$LEAN_PATH"
"$sdk" -DwarningAsError=true -o Apps.olean Apps.lean
python3 "$here/cases.py" gen >inputs
mapfile -t files <inputs
"$sdk" --run "$here/Role.lean" set "$P" "${files[@]}" > set.log
python3 "$here/cases.py" run
"$sdk" --run "$here/Role.lean" read "${files[@]}" *.so.acf1 > roles.log
python3 "$here/overlap.py" gen >watchinputs
mapfile -t watched <watchinputs
"$sdk" --run "$here/WatchCommand.lean" "$P" "${watched[@]}" > watch-set.log 2>&1
python3 "$here/overlap.py" run
python3 "$here/alternative.py" gen >altinputs
mapfile -t alternatives <altinputs
"$sdk" --run "$here/WatchCommand.lean" "$P" "${alternatives[@]}" > alt-set.log
python3 "$here/alternative.py" run > altrows
"$sdk" --run "$here/Role.lean" read exact-runtime.watch exact-runtime.watch.changed.{acf1,cpp} published-then-{hide,scrub}.so scrubbed.watch.changed.f676 >altroles
"$sdk" --run "$here/WatchRead.lean" exact-runtime.watch "$P:$P" exact-runtime.watch.changed.{f676,cpp} owner-hidden.watch.changed.f676 published-then-hide.so scrubbed.watch.changed.f676 published-then-scrub.so >watch-read.log
"$sdk" --run "$here/PrepareRead.lean" exact-runtime.watch owner-hidden.watch >prepare.log
python3 "$here/scanner.py"
python3 "$here/check.py" "$here/evidence"
