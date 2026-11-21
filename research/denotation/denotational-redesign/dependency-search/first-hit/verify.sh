#!/bin/sh
set -eu
# SDK, PRODUCT and the two arguments name exact, existing inputs.
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
src=$(realpath "$1")
out=$(realpath "$2")
printf '%s  %s\n' f03991fe39046b1fa6769773433ac103bcef0c71a25fe661fa99bd352f41041f "$src" 9d16ba9a31bed0c754902463e6d339a7b6a5b407fc8393d73717360ced95fb01 "$out" | sha256sum --check --status
w=$(mktemp -d)
trap 'rm -rf "$w"' EXIT
cd "$here"
repo=$(git rev-parse --show-toplevel)
dual=$repo/research/production-cli-parity/dual-path-provider
export PATH="$SDK/bin:$PATH"
export LEAN_PATH="$w:$PRODUCT"
cp "$dual/normalize/selector/Selected.lean" "$dual/package-contract/retag/Runtime.lean" "$w"
printf '%s  %s\n' c4642459ad2228598300b54a89bf7f3cf23c249dfa09f8d1d43616bc832a0d96 "$w/Runtime.lean" | sha256sum --check --status
(cd "$w" && lean -DwarningAsError=true -o Selected.olean Selected.lean && lean -DwarningAsError=true -o Runtime.olean Runtime.lean)
for route in via-core-law direct core-implementation; do
  d=$w/$route
  mkdir "$d"
  cp ../FiniteNeed.lean ../FiniteNeedControls.lean First.lean Reached.lean PackageHit.lean Controls.lean Real.lean "$d/"
  case "$route" in
    via-core-law) law=ViaFind; cp ViaFind.lean "$d/";;
    direct) law=ViaWalk; cp ViaWalk.lean "$d/"; sed 's/import ViaFind/import ViaWalk/;s/first_iff e\.probe/first_direct e.probe/g' Reached.lean > "$d/Reached.lean";;
    core-implementation)
      law=ViaFind
      patch -s "$d/FiniteNeed.lean" < finite.patch
      sed '/^def reply :/,/^def stopping/{ /^def stopping/!d; }' First.lean > "$d/First.lean"
      sed '/^def offered :/,/^theorem first_iff/{ /^theorem first_iff/!d; };s/rw \[walk_find\]/unfold walk/' ViaFind.lean > "$d/ViaFind.lean";;
  esac
  (cd "$d"
   export LEAN_PATH="$d:$w:$PRODUCT"
   for mod in FiniteNeed First "$law" Reached PackageHit FiniteNeedControls Controls; do
     lean -DwarningAsError=true -o "$mod.olean" "$mod.lean"
   done
   leanchecker Controls
   lean -DwarningAsError=true --run Real.lean "$src" "$out")
done
