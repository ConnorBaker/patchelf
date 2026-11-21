#!/bin/bash
# Fresh AArch64 working stage; the upstream fixture hashes include original compile paths.
set -eu
r=$(realpath "$1"); d=$(realpath "$2"); sdk=$(realpath "$3"); cli=$(realpath "$4")
packet=$(dirname "$(realpath "$0")")
mkdir -p "$d/packet"
oldpath=research/production-cli-parity/runpath-runtime-refinement/shadow-provider/mapped-version-need/action/ordinary-path-set/mixed-publication/shipping/source-total/native-4f4160d1
for f in suite.py mixed.py relocate.py check.py interpreted.json; do git -C "$r" show "5724898e2:$oldpath/$f" > "$d/packet/$f"; done
helpers=$d/packet
dir(){ dirname "$(git -C "$r" diff-tree --no-commit-id --name-only -r "$1" | rg '/README.md$')"; }
build=$r/$(dir 1ae634200); binder=$r/$(dir aed452309); last=$packet/../native-eff95d10; prior=$last
fixtures=$r/$(dir d8c95dd69)/../../fixtures.sh
rev=c92c8d1436b2352795c68f6a4abe5803fe658df2
cache=$HOME/.cache/patchelf-research
kit=$cache/retired-experiments/suite-native-parents-20261120
ref=$kit/linked-inputs/direct/reference-patchelf
echo "48efde6a0b19fe6d6f371f770f2a67323b5c656fdb0cc93ea1217b3903ab4261  $ref"|sha256sum -c -
mkdir "$d/parent"
cp "$prior/bindings.json.gz" "$d/parent/bindings.json.gz"; cp "$last/suite.json.gz" "$d/parent/suite.json.gz"

h=5c13160f6dbb69d12145eb10cecb960e7af8e0bd3f3dfa7222e09f0abaf42f14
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
echo "c08a20f024939600f0176b6515faeb9d8196accbcf79f8bd39c83c9d47082d5c  $d/native"|sha256sum -c -
python3 "$helpers/suite.py" "$d" "$r" "$rev"
python3 "$helpers/mixed.py" --repo "$r" --candidate "$d/native" --previous "$d/previous" --upstream "$ref" --qemu "$d/guestkit/usr/bin/qemu-i386-static" --loader "$d/guestkit/cross-i386/prefix/usr/i686-linux-gnu/lib/ld-linux.so.2" --report "$d/mixed.json" --emit-inputs "$d/inputs"
python3 "$helpers/relocate.py" "$d"
python3 "$packet/check-eff.py" "$d"

h=c5f0be9097aefe027baf43691c54b194a8a67cbea0c477401607826d8754b662
zstd -qdc "$cache/verified-native/$h/patchelf.zst" > "$d/prior4f"; chmod 555 "$d/prior4f"
echo "$h  $d/prior4f" | sha256sum -c -
python3 "$packet/located-inputs.py" "$r" "$d"
cp "$packet/located-reuse.py" "$d/located-reuse.py"
git -C "$r" show "29365e810:research/production-cli-parity/runpath-runtime-refinement/shadow-provider/mapped-version-need/action/ordinary-path-set/mixed-publication/shipping/source-total/located-provider/native-eff95d10/located-native.json.gz" > "$d/located-baseline.json.gz"
python3 "$d/located-reuse.py"
python3 "$packet/readback.py" "$d"
python3 "$packet/guests.py" "$d/guestkit/usr/bin/qemu-i386-static" "$d/guestkit/cross-i386/prefix/usr/i686-linux-gnu/lib/ld-linux.so.2" "$d/pkg" "$d/located-native/candidate/single" "$d/located-native/candidate/duplicate" "$d/located-native/candidate/single-equal" "$d/located-native/candidate/occupied-equal" "$d/located-native/candidate/held-equal"

python3 "$packet/retention-inputs.py" "$d"
for f in retention-native.py retention-guests.py version-readback.py; do cp "$packet/$f" "$d/$f"; done
python3 "$d/retention-native.py"
python3 "$d/version-readback.py"
python3 "$d/retention-guests.py"
python3 "$packet/retention-check.py" "$d"

for f in comparison.py typed-deps.py; do cp "$packet/$f" "$d/$f"; done
python3 "$d/comparison.py"
python3 "$d/typed-deps.py" "$sdk"
