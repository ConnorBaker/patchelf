#!/bin/sh
set -eu
repo=$(realpath "$1");out=$(realpath -m "$2")
cxx=/nix/store/xvdh2wh8m6s78gfjb85gjyzb809rlchq-clang-wrapper-22.1.8/bin/clang++
store=/nix/store/llaxmad0fxwg9a2izaw7bid76lnrnqcl-nix-store-pgo-2.36.0pre/lib
util=/nix/store/z4c33am7azjwsszi9hnxwnvz4l4r5nil-nix-util-pgo-2.36.0pre/lib
"$cxx" -std=c++23 \
 -I/nix/store/5b3k99jm6gznlckf8q54b0s1nd2bnvsg-nix-store-pgo-2.36.0pre-dev/include \
 -I/nix/store/01y7idxp15ry6g5arvnm2v3pszz91624-nix-util-pgo-2.36.0pre-dev/include \
 -I/nix/store/z5cfgrqs8iax0ibplrrlgqff4y3yyr96-boost-pgo-1.89.0-dev/include \
 -I/nix/store/56lac0vzr17lgqkcwln2mxf68rm1dgvn-nlohmann_json-3.12.0/include \
 "$repo/research/production-cli-parity/installed-nix-version-needs/new-spelling/nar-regular-framing/frame.cc" \
 -L"$store" -L"$util" -Wl,-rpath,"$store:$util" -Wl,--allow-shlib-undefined -lnixstore -lnixutil -o "$out"
