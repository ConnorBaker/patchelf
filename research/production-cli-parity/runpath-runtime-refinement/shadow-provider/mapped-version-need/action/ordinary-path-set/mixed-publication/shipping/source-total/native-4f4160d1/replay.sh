#!/bin/bash
# Fresh AArch64 working stage; the upstream fixture hashes include original compile paths.
set -eu
r=$(realpath "$1"); d=$(realpath "$2"); sdk=$(realpath "$3"); cli=$(realpath "$4")
packet=$(dirname "$(realpath "$0")")
dir(){ dirname "$(git -C "$r" diff-tree --no-commit-id --name-only -r "$1" | rg '/README.md$')"; }
build=$r/$(dir 1ae634200); binder=$r/$(dir aed452309); last=$r/$(dir 3c143aead); prior=$r/$(dir 6d471aa6)
fixtures=$r/$(dir d8c95dd69)/../../fixtures.sh
rev=4f4160d102aedd37d83cdfce8a12b9947b376e76
cache=$HOME/.cache/patchelf-research
kit=$cache/retired-experiments/suite-native-parents-20261120
ref=$kit/linked-inputs/direct/reference-patchelf
echo "48efde6a0b19fe6d6f371f770f2a67323b5c656fdb0cc93ea1217b3903ab4261  $ref"|sha256sum -c -
mkdir "$d/parent" "$d/packet"
cp "$prior/bindings.json.gz" "$d/parent/bindings.json.gz"; cp "$last/suite.json.gz" "$d/parent/suite.json.gz"
cp "$packet/interpreted.json" "$d/packet/"
h=08fab0861f3363a70dd0646ae4ba89a1cf9a169a5fd120b91aa2bffe189ccbcd
zstd -qdc "$cache/verified-native/$h/patchelf.zst" > "$d/previous";chmod 555 "$d/previous"
echo "$h  $d/previous"|sha256sum -c -
coord=/tmp/patchelf-c6-suite-yIs0vx3G
zshprefix=/tmp/patchelf-production-suite-mo5suxcq
test ! -e "$coord" && test ! -e "$zshprefix"
sh "$fixtures" "$d" "$r"
# The only two exact-path fixtures created by fixtures.sh are exclusive to this run.
cleanup(){ test "$(readlink "$d/up")" != "$coord/up" || rm -rf -- "$coord"; test "$(readlink "$zshprefix/completion-tools")" != "$d/tools/completion-tools" || rm -rf -- "$zshprefix"; }
trap cleanup EXIT
python3 "$kit/recover.py" "$d/guestkit" usr/bin/qemu-i386-static cross-i386/prefix/usr/i686-linux-gnu/lib/ld-linux.so.2
sh "$build/build.sh" "$r" "$d" "$sdk" "$cli" "$rev"
python3 "$binder/bind.py" "$d" "$r" "$rev"
cp "$d/product/lean/.lake/build/bin/patchelf" "$d/native"
echo "c5f0be9097aefe027baf43691c54b194a8a67cbea0c477401607826d8754b662  $d/native"|sha256sum -c -
python3 "$packet/suite.py" "$d" "$r" "$rev"
python3 "$packet/mixed.py" --repo "$r" --candidate "$d/native" --previous "$d/previous" --upstream "$ref" --qemu "$d/guestkit/usr/bin/qemu-i386-static" --loader "$d/guestkit/cross-i386/prefix/usr/i686-linux-gnu/lib/ld-linux.so.2" --report "$d/mixed.json" --emit-inputs "$d/inputs"
python3 "$packet/relocate.py" "$d"
python3 "$packet/check.py" "$d"
