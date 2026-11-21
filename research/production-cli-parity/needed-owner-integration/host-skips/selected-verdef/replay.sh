#!/bin/sh
# On the recorded AArch64 host, supply the research repository and cached Lean 4.29.1 SDK.
set -eu
repo=$(realpath "$1");sdk=$(realpath "$2");self=$(dirname "$(realpath "$0")")
w=$(mktemp -d);trap 'rm -rf "$w"' EXIT
cache=$HOME/.cache/patchelf-research
kit=$cache/retired-experiments/suite-native-parents-20261120
sha=08fab0861f3363a70dd0646ae4ba89a1cf9a169a5fd120b91aa2bffe189ccbcd
zstd -qdc "$cache/verified-native/$sha/patchelf.zst" >"$w/editor";chmod 555 "$w/editor"
python3 "$kit/recover.py" "$w/x" usr/bin/qemu-x86_64-static cross-x86_64/prefix/usr/x86_64-linux-gnu/lib/libc.so.6 cross-x86_64/prefix/usr/x86_64-linux-gnu/lib/ld-linux-x86-64.so.2 cross-x86_64/prefix/usr/x86_64-linux-gnu/lib64/ld-linux-x86-64.so.2
python3 "$self/audit.py" "$repo" "$w/editor" "$kit/linked-inputs/direct/reference-patchelf" "$sdk/bin/ld.lld" "$w/x/usr/bin/qemu-x86_64-static" "$w/x/cross-x86_64/prefix/usr/x86_64-linux-gnu" "$w/report.json"
gzip -dc "$self/report.json.gz" |cmp - "$w/report.json"
