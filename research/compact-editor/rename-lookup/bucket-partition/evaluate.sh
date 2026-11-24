set -eu
d=$1
export LEAN_PATH="$d:$LEAN_PATH"
for sty in gnu sysv both; do
 lean --run "$d/CheckFiles.lean" "$d/test/$sty/source" "$d/test/$sty/out" vapi new_versioned_provider
done
lean --run "$d/CheckFiles.lean" "$d/test/sem-selected/unreachable.so" "$d/test/sem-selected/rename-one.so" old_name changed_name
lean --run "$d/CheckFiles.lean" "${NIX_LIBZ:-/nix/store/046lzpf3pxmv5mmvmlkf9vpcpqp0kmnm-zlib-1.3.1/lib/libz.so.1.3.1}" "$d/test/libz-patchelf" zlibVersion zlibRenamed
lean --run "$d/CheckFiles.lean" "$d/test/bloom/stale/in.so" "$d/test/bloom/stale/groups" vapi new_versioned_provider
