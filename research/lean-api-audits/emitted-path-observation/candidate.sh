#!/bin/sh
set -eu
: "${OBSERVED_BUILD:?}" "${CLI_IMPORTS:?}" "${LEAN:?}" "${POSIX_DYNLIB:?}"
export LEAN_PATH="$OBSERVED_BUILD/imports:$CLI_IMPORTS"
HERE=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
exec "$LEAN" --load-dynlib="$POSIX_DYNLIB" --root="$HERE" --run "$HERE/Run.lean" "$@"
