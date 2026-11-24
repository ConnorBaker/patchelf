#!/bin/bash
set -eu
cd /distribution
lean=$1
cpp=$2
root=/tmp/property-packages
mkdir -p "$root"
gcc-13 -O2 observe.c -ldl -o "$root/observe"
echo PROPERTY_START
sha256sum libz.so.1.3 request.so "$lean" "$cpp"
for file in libz.so.1.3 request.so; do
  echo "original $file"; readelf -lW "$file" | grep -E 'NOTE |GNU_PROPERTY'
done
check() {
  exe=$1; symbol=$2; echo "observe $exe"; "$root/observe" "$exe" "$symbol" > "$root/current"; cat "$root/current"
}
showfile() {
  echo "disk $1"; sha256sum "$1"; readelf -lW "$1" | grep -E 'NOTE |GNU_PROPERTY'
  readelf -x .note.gnu.property "$1" | grep '0x' || :
  readelf -x .note.nixos.ldcache "$1" 2>/dev/null | grep '0x' || :
}
cp libz.so.1.3 "$root/original.so"; check "$root/original.so" zlibVersion
grep -q '^runtime PROPERTY 8 5 474e5500 ' "$root/current"
for kind in cpp lean; do
  ed="$cpp"; test "$kind" = cpp || ed="$lean"
  echo "distribution $kind"
  "$ed" --build-resolution-cache --output "$root/$kind.bare" libz.so.1.3
  cmp libz.so.1.3 "$root/$kind.bare"
  if "$ed" --set-rpath '/lib/x86_64-linux-gnu' --build-resolution-cache --output "$root/$kind.compound" libz.so.1.3; then
    echo "compound $kind 0"; showfile "$root/$kind.compound"; check "$root/$kind.compound" zlibVersion
  else
    st=$?; echo "compound $kind $st"; test ! -e "$root/$kind.compound"
  fi
done
"$cpp" --set-rpath '/lib/x86_64-linux-gnu' --output "$root/distro-path.so" libz.so.1.3
showfile "$root/distro-path.so";check "$root/distro-path.so" zlibVersion
for kind in cpp lean; do
  ed="$cpp"; test "$kind" = cpp || ed="$lean"
  if "$ed" --build-resolution-cache --output "$root/$kind.conditioned" "$root/distro-path.so"; then
    echo "conditioned $kind 0"; showfile "$root/$kind.conditioned"; check "$root/$kind.conditioned" zlibVersion
  else
    st=$?; echo "conditioned $kind $st"; test ! -e "$root/$kind.conditioned"
  fi
done
for kind in orig cpp lean; do
  build="$root/build-$kind"; mvdir="$root/moved-$kind"
  mkdir -p "$build/lib"
  cp libz.so.1.3 "$build/lib/libz.so.1"
  case $kind in orig) cp request.so "$build/request.so";; cpp) "$cpp" --build-resolution-cache --output "$build/request.so" request.so;; lean) "$lean" --build-resolution-cache --output "$build/request.so" request.so;; esac
  showfile "$build/request.so"; mv "$build" "$mvdir"
  check "$mvdir/request.so" packageVersion
  grep -q "^provider 1.3 $mvdir/lib/libz.so.1$" "$root/current"
  grep -q '^runtime PROPERTY 8 5 474e5500 020000c0040000000100000000000000$' "$root/current"
  if test "$kind" != orig; then
    grep -q '4e69784f5300 6c69627a2e736f2e31003f244f524947494e2f6c69620000$' "$root/current"
  fi
  mv "$mvdir/lib/libz.so.1" "$mvdir/lib/away"
  if "$root/observe" "$mvdir/request.so" packageVersion 2>"$root/error"; then echo BAD_WITHDRAWAL;exit 1; else grep -q libz.so.1 "$root/error";fi
  echo "withdrawn $kind $(cat "$root/error")"
done
echo PROPERTY_COMPLETE
