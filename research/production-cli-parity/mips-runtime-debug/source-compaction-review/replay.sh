#!/usr/bin/env bash
set -eu
if (( $# < 6 )); then
  echo "usage: $0 NEW-REVIEW-DIR SDK PRODUCT-LEAN BINARY FIXTURE-DIR SOURCE-DIR..." >&2
  exit 2
fi
here=$(cd "$(dirname "$0")" && pwd)
dst=$(realpath -m "$1"); sdk=$(realpath "$2"); product=$(realpath "$3"); binary=$(realpath "$4"); fixtures=$(realpath "$5"); shift 5
mkdir "$dst"; mkdir "$dst/src" "$dst/imports" "$dst/log"
cp "$here"/{fresh.py,controls.py,binding.py,selected.json,finish} "$dst/"
cp "$here/Audit.lean" "$dst/src/"
python3 "$dst/binding.py" "$product" "$dst/product.json"
python3 "$dst/fresh.py" "$product" "$sdk" "$binary" "$@" >"$dst/build.log"
bash "$dst/finish" "$sdk" "$product" "$binary" "$fixtures"
