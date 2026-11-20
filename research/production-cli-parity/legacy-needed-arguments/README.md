# Legacy dependency command and POSIX byte names

The legacy `replace-needed OLD NEW FILE` command first expands each `@file` argument as trimmed UTF-8 text. Its Cli grammar then selects the two dependency operands, input, output and common options. A literal dependency name is an arbitrary NUL-free byte string. `--replace-needed` has a different grammar for its operands, including a literal initial @. [Command definitions and common flags](../../../lean/Patchelf/CLI.lean) · [Legacy response handling and actual parser](../../../lean/Patchelf/Main.lean) · [Upstream-style flag analysis](../needed-argument-bytes/README.md).

On the rare path where an original legacy argument contains U+FFFD after text decoding, argv position recovers each token’s bytes. `legacyOperand` also distinguishes a non-UTF-8 response *filename* from the U+FFFD filename while enforcing the established UTF-8 rule on its contents. Cli first processes the resolved text with its existing command, flags and extensions. The same parser then processes a one-character-per-byte representation of those tokens. ASCII option syntax survives intact, so the resulting old and new positional values carry the bytes from the physical argv slots Cli consumed. The command uses the normal validated file and output fields after comparing each to its byte-valued counterpart. A non-UTF-8 input or output path explicitly refuses before publication. Error/help handling follows the normal validation route. Other legacy commands keep their existing text interface.

The implementation adds 39 net physical Lean lines and 28 test lines at source `38ed328b4bbbf3724cb6ea7d9a96e96afe41e854` over `1fc1742`. The byte projection has a kernel-checked round trip for every byte array, including malformed UTF-8. The [codec law](ByteCodec.lean) reproduces the concrete expressions in the parser and checks with the standard axiom set on Lean 4.29.1. Cli's complete grammar and external argv/file reads have finite controls here. The [production byte-request theorem](../needed-argument-bytes/SourceRequest.lean) covers the subsequent stored substitution on its source profile.

The independent ELF inspector reads ordered dependency and version filenames from the runtime and linked sections of each file. The two original dependencies are FF6B6579 and EFBFBD6B6579. The output can legitimately contain both. Experiments cover `-o PATH`, `-oPATH`, `--output=PATH`, interleaved options, the `--` terminator, plus UTF-8 input and output filenames indistinguishable from the rendered FF/FE operands. A separate case recovers exactly the byte sequence 01 through FF as one requested new ELF string. The @file controls distinguish different physical response filenames, preserve trimming, leave an initial @ from file contents literal and reject invalid UTF-8 contents. The help, unknown-flag and missing-response errors preserve the former exit, stdout and stderr. Invalid literal input/output path controls keep the destination sentinel, including a deliberately colliding filename. [Exact argv, source/expected/emitted names, return codes and output hashes](results.json.gz).

For the installed AArch64 true control, changing the first byte of its libc dependency to FF yielded a loader failure. Both old and corrected legacy commands returned exit zero. The old output still required FFibc.so.6 and exited 127. The corrected output requested libc.so.6 and exited zero. This test makes the legacy output executable before running it, and records its prior mode. Neither result implies whole-loader equivalence.

The entire sixteen-case replay and the codec proof also ran on the joined successor `146ba2d1442bd6fc2f6182b2368ad958592621d3` and parent `97d7995`. The full case observations were identical to the first pair. [Joined binary hashes and case digest](joined.json).

```sh
python3 replay.py --parent "$PARENT" --candidate "$CANDIDATE" --repo "$REPO" \
    --true /usr/bin/true --out results-local.json
(cd "$REPO/lean" && lake env lean -DwarningAsError=true -DmaxHeartbeats=200000 \
    ../research/production-cli-parity/legacy-needed-arguments/ByteCodec.lean)
```

The first command requires a native little-endian ELF64 Linux C toolchain, the two selected Lean binaries, Python 3, the immutable repository source, and the installed true fixture containing one libc.so.6 C string. [Replay implementation](replay.py).
