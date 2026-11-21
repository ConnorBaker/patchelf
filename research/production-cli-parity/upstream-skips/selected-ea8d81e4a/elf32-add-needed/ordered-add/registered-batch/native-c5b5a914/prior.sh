set -eu
D=/tmp/patchelf-native-c5b5-frozen
R=/home/connorbaker/Packages/patchelf-lean-rebased
ref=/home/connorbaker/.cache/patchelf-research/retired-experiments/suite-native-parents-20261120/linked-inputs/direct/reference-patchelf
q=$D/guestkit/usr/bin/qemu-i386-static
ld=$D/guestkit/cross-i386/prefix/usr/i686-linux-gnu/lib/ld-linux.so.2
python3 "$D/located-inputs.py" "$R" "$D"
python3 "$D/retention-inputs.py" "$D"
python3 "$D/located-native-current.py"
python3 "$D/retention-native.py"
python3 "$D/retention-check.py" "$D"
python3 "$D/retention-guests.py"
python3 "$D/packet/mixed.py" --repo "$R" --candidate "$D/native" --previous "$D/previous" --upstream "$ref" --qemu "$q" --loader "$ld" --report "$D/mixed.json" --emit-inputs "$D/inputs"
python3 "$D/packet/relocate.py" "$D"
python3 "$D/check-eff.py" "$D"
python3 "$D/provider-native.py" "$R"
python3 "$D/standalone-native.py"
git -C "$R" show 6b28846048289650190e9687cf5dd21d389a93d5:research/production-cli-parity/provider-name-retention/fixtures.tar.gz > "$D/provider/fixtures.tar.gz"
mkdir -p "$D/provider/guest/sysroot/lib"
cp "$ld" "$D/provider/guest/sysroot/lib/ld-linux.so.2"
python3 "$D/provider/guest/replay.py" --candidate "$D/native" --selected "$D/previous" --upstream "$ref" --qemu "$q" --sysroot "$D/provider/guest/sysroot"
mkdir "$D/nodeflib/cases"
cd "$R"
python3 "$D/nodeflib/Inputs.py" "$D/nodeflib/cases"
PROOF_SDK=/home/connorbaker/.cache/patchelf-research/sdk-recovery-20261120/lean-4.29.1-linux_aarch64/bin python3 "$D/nodeflib/commands.py" "$D/nodeflib"
