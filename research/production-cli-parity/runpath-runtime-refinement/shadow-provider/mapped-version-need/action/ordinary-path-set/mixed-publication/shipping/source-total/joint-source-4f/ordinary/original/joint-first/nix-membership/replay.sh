#!/bin/sh
set -eu
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
repo=$(git -C "$here" rev-parse --show-toplevel)
nixsrc=${1:-"$HOME/Packages/nix"}
cli=/nix/store/ps20z0si9yp6zyk8101hp6mvhz2zfmip-nix-pgo-2.36.0pre20261113_602cd88/bin/nix
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT HUP INT TERM
python3 "$here/bindings.py" "$repo" "$nixsrc" "$cli" > "$tmp/bindings.json"
cmp "$here/bindings.json" "$tmp/bindings.json"
tar -xzf "$here/elf-images.tar.gz" -C "$tmp"
sh "$here/build-frame.sh" "$repo" "$tmp/frame"
ldd -r "$tmp/frame" > "$tmp/linked" 2>&1
if grep -E 'not found|undefined symbol' "$tmp/linked"; then exit 1; fi
for lib in /nix/store/llaxmad0fxwg9a2izaw7bid76lnrnqcl-nix-store-pgo-2.36.0pre/lib/libnixstore.so.2.36.0 /nix/store/z4c33am7azjwsszi9hnxwnvz4l4r5nil-nix-util-pgo-2.36.0pre/lib/libnixutil.so.2.36.0; do
    grep -Fq "$lib" "$tmp/linked"
    ldd "$cli" | grep -Fq "$lib"
done
python3 "$here/verify.py" "$here/.." "$tmp" "$tmp/frame" "$cli" "$tmp/report.json"
gzip -dc "$here/report.json.gz" | cmp - "$tmp/report.json"
echo '78 SHA-bound ELF scans, candidate restriction, registered control and all NAR streams agree.'
