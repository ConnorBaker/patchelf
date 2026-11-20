#!/bin/sh -eu
cd "$(dirname "$0")/.."
command -v "${CC:-cc}" >/dev/null || exit 77
: "${PATCHELF_BIN:=$(pwd)/../.lake/build/bin/patchelf}"
export PATCHELF_BIN
python3 fixtures/add-raw-path.py
