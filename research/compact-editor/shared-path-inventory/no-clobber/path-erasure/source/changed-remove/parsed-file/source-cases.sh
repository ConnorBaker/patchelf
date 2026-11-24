#!/bin/sh
set -eu
editor=$(cd "$1" && pwd)
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
cd "$work"
tool="$editor/.lake/build/bin/patchelf"
export LEAN_PATH="$(cd "$editor" && lake -d proofs env printenv LEAN_PATH)"
unset PATCHELF_DEBUG LD_LIBRARY_PATH
guest() {
  expected=$1; shift
  rc=0; "$@" 2>guest.err || rc=$?
  test "$rc" = "$expected"
}
predict() { REMOVE_ORIGINAL="$1" lean "$here/Predict.lean"; }
case_run() {
  src=$1
  cp "$src" original-bytes
  predict "$src"
  if cmp -s original-bytes predicted; then exit 1; fi
  "$tool" --print-needed "$src" > original-needed
  readelf -d "$src" | grep -Eq '\((RUNPATH|RPATH)\)'
  for mode in bare flagged; do
    set --
    if [ "$mode" = flagged ]; then set -- --no-clobber-old-sections; fi
    cp "$src" "$mode"; chmod u+w "$mode"; touch -d @1000000000 "$mode"
    "$tool" "$@" --remove-rpath "$mode" > stdout 2> stderr
    test ! -s stdout && test ! -s stderr
    test "$(stat -c %Y "$mode")" != 1000000000
    printf '%s' sentinel > "$mode.out"; chmod u+x "$mode.out"
    "$tool" "$@" --remove-rpath --output "$mode.out" "$src" > stdout 2> stderr
    test ! -s stdout && test ! -s stderr
    for result in "$mode" "$mode.out"; do
      cmp predicted "$result"
      "$tool" --print-rpath "$result" > path; printf '\n' | cmp - path
      "$tool" --print-needed "$result" > needed; cmp original-needed needed
      readelf -d "$result" > dynamic
      if grep -Eq '\((RUNPATH|RPATH)\)' dynamic; then exit 1; fi
    done
  done
  cmp original-bytes "$src"
}
mkdir lib
echo 'int answer(void) { return 73; }' > answer.c
echo 'extern int answer(void); int main(void) { return answer(); }' > use.c
cc -shared -fPIC answer.c -Wl,-soname,libprivate-answer.so -o lib/libprivate-answer.so
for rpath in '-Wl,-rpath,$ORIGIN/lib' '-Wl,--disable-new-dtags,-rpath,$ORIGIN/lib' '-Wl,-rpath,'; do
  cc use.c -Llib -lprivate-answer "$rpath" -o original
  if [ "$rpath" = '-Wl,-rpath,' ]; then guest 127 ./original; else guest 73 ./original; fi
  guest 73 env LD_LIBRARY_PATH="$PWD/lib" ./original
  case_run original
  for out in bare flagged bare.out flagged.out; do
    guest 127 "./$out"
    guest 73 env LD_LIBRARY_PATH="$PWD/lib" "./$out"
  done
done
if [ "$#" -eq 2 ]; then
  case_run "$2"
  "$tool" --build-resolution-cache --output cached "$2"
  "$tool" --no-clobber-old-sections --remove-rpath --output cached-out cached
  if predict cached; then exit 1; fi
fi
"$tool" --remove-rpath --output same bare
cmp bare same
if predict bare; then exit 1; fi
