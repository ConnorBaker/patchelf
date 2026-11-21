#!/bin/sh
set -eu
sdk=$(realpath "$1")
lean=$(realpath "$2")
packet=$(dirname "$(realpath "$0")")
export PATH="$sdk:$PATH"
export LEAN_PATH="$lean/.lake/build/lib/lean:$lean/.lake/packages/Cli/.lake/build/lib/lean"
(cd "$lean" && leanchecker Patchelf.Elf.ByteRoundtrip Patchelf.Elf.OpAdapterPreservation Patchelf.Elf.OpToElfFactor Patchelf.Elf.OpToElfFactorGrow Patchelf.Elf.OpToElfFactorGrowDynstr Patchelf.Elf.GrowEOFDisjointOfBase Patchelf)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cp "$packet/CacheDefault.lean" "$work"
(cd "$work" && export LEAN_PATH="$work:$LEAN_PATH" && lean -DwarningAsError=true -o CacheDefault.olean CacheDefault.lean && leanchecker CacheDefault)
