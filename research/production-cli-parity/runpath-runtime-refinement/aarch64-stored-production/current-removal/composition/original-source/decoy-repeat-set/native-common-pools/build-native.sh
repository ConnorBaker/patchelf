#!/usr/bin/env bash
# SDK is the Lean 4.29.1 installation. Both checkouts and the original native
# cache are supplied independently by the caller. WORK must be a new directory.
set -euo pipefail
: "${PARENT_LEAN:?}" "${CANDIDATE_REPO:?}" "${PARENT_RECEIPT:?}" "${SDK:?}" "${WORK:?}"
mkdir "$WORK"
here=$(cd "$(dirname "$0")" && pwd)
git -C "$CANDIDATE_REPO" worktree add --no-checkout --detach "$WORK/repo" 3d4db3fdf833948d67990bb34694b3db8aaaab46
git -C "$WORK/repo" checkout HEAD -- lean version
cp -a --reflink=auto "$PARENT_LEAN/.lake" "$WORK/repo/lean/.lake"
python3 "$here/reverse.py" --parent "$PARENT_LEAN" --target "$WORK/repo/lean" --out "$WORK/reverse.json"
(cd "$WORK/repo/lean" && PATH="$SDK/bin:$PATH" "$SDK/bin/lake" build patchelf:exe) > "$WORK/build.log" 2>&1
python3 "$here/audit.py" --parent "$PARENT_LEAN" --target "$WORK/repo/lean" --reverse "$WORK/reverse.json" --parent-receipt "$PARENT_RECEIPT" --out "$WORK/bindings.json"
