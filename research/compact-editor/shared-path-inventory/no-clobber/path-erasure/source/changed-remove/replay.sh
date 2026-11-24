#!/bin/sh
set -eu
# Pass the built d19257ac5 editor directory, plus an optional Nix libpng pathname.
editor=$(cd "$1" && pwd)
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
(cd "$editor" && ./proofs/check)
cp "$here"/*.lean "$work/"
cd "$work"
export LEAN_PATH="$work:$(cd "$editor" && lake -d proofs env printenv LEAN_PATH)"
for module in RemoveSource RemoveFile; do
  lean -DwarningAsError=true -o "$module.olean" "$module.lean"
done
leanchecker --fresh RemoveFile
tool="$editor/.lake/build/bin/patchelf"
unset PATCHELF_DEBUG LD_LIBRARY_PATH
mkdir lib
echo 'int answer(void) { return 73; }' > answer.c
echo 'extern int answer(void); int main(void) { return answer(); }' > use.c
cc -shared -fPIC answer.c -Wl,-soname,libprivate-answer.so -o lib/libprivate-answer.so
case_run() {
  "$tool" --remove-rpath --output bare "$1"
  "$tool" --no-clobber-old-sections --remove-rpath --output flagged "$1"
  cmp bare flagged
  REMOVE_ORIGINAL="$1" REMOVE_RESULT=bare lean Probe.lean
}
returns() {
  expect=$1
  shift
  rc=0
  "$@" || rc=$?
  test "$rc" = "$expect"
}
for rpath in '-Wl,-rpath,$ORIGIN/lib' '-Wl,--disable-new-dtags,-rpath,$ORIGIN/lib' '-Wl,-rpath,'; do
  cc use.c -Llib -lprivate-answer "$rpath" -o original
  case_run original
  returns 73 env LD_LIBRARY_PATH="$PWD/lib" ./flagged
  returns 127 ./bare
done
if [ "$#" -eq 2 ]; then
  case_run "$2"
  "$tool" --build-resolution-cache --output cached "$2"
  "$tool" --no-clobber-old-sections --remove-rpath --output cached-out cached
  returns 1 env REMOVE_ORIGINAL=cached REMOVE_RESULT=cached-out lean Probe.lean
fi
"$tool" --remove-rpath --output same bare
cmp bare same
returns 1 env REMOVE_ORIGINAL=bare REMOVE_RESULT=same lean Probe.lean
