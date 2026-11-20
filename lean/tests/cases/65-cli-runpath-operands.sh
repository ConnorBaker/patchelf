#!/bin/sh -eu
cd "$(dirname "$0")/.."
: "${PATCHELF_BIN:=$(pwd)/../.lake/build/bin/patchelf}"
export PATCHELF_BIN
exec python3 fixtures/runpath-operands.py
