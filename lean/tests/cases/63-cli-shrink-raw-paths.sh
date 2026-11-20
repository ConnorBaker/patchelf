#!/bin/sh -eu
cd "$(dirname "$0")/.."
[ "$(uname -s)" = Linux ] && command -v "${CC:-cc}" >/dev/null && command -v readelf >/dev/null || exit 77
: "${PATCHELF_BIN:=$(pwd)/../.lake/build/bin/patchelf}"
export PATCHELF_BIN
python3 fixtures/shrink-raw.py
