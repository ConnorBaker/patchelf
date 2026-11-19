# Explicit output on the production flag entry point

When the parser action equals `pure (.files a)` and the parsed arguments select a nonempty `--output DEST`, `run_parsed_output` unfolds the production `runFlags` and proves that the actual `flagFile` call receives `some DEST` in its options. It keeps the environment lookup, debug logging, file iteration, and exception handler. For literal path and destination operands, `parse_request` handles the parser prefix with an arbitrary remaining argument list. `parse_one_file` supplies the full parser result for the relative filename `input.elf`. Operands beginning with `@` are resolved by filesystem IO in this parser. [Equations](Output.lean) · [Argument parser](../../../lean/Patchelf/CLI/FlagArgs.lean)

Whenever the publisher receives such an output selection and the computed byte array, `publish_explicit` establishes equality of the actual Lean IO actions. The publisher checks whether the destination exists, writes those exact bytes with `IO.FS.writeBinFile`, and on a non-Windows platform calls `chmod +x -- DEST` if the prior existence check returned false. A nonzero chmod exit raises an IO error with its stderr after the write. The equality also holds when the transformation returns bytes equal to its input. Empty output operands are filtered out when `runFlags` computes the destination option. [Production action and routing](../../../lean/Patchelf/CLI/Flags.lean) · [Pinned Lean write operation](https://github.com/leanprover/lean4/blob/f72c35b3f637c8c6571d353742168ab66cc22c00/src/Init/System/IO.lean#L1046-L1051)

The existence check follows symlinks and maps metadata failure to false. It is followed by a separate open-for-writing operation. The theorem describes that sequence, including its error exits. Filesystem access, an executable chmod, and concurrent path changes remain environmental. The pure ELF construction and any validation needed to reach this publisher have their own obligations. [Pinned Lean existence check](https://github.com/leanprover/lean4/blob/f72c35b3f637c8c6571d353742168ab66cc22c00/src/Init/System/IO.lean#L1165-L1171)

On the tracked i386 fixture, the real flag CLI wrote identical changed bytes to an existing mode-0604 file and to a fresh file. With umask 0022, the former retained mode 0604 and the latter ended at 0755. An output-only call also created an exact copy. When a test-only chmod exited 7, the CLI returned 1 and the newly written bytes remained with mode 0644. Every write was inside a temporary directory, and the source hash was checked after all cases. [Portable controls](check.py) · [Measured hashes and modes](control.json)

The tested production revision is `3b5f6f9a8e90e8e9bf6d3dba2d345f8d0210ab2f`, using Lean 4.29.1. To repeat the proof, set `SDK` to that SDK, `PROJECT` to the built production Lean project, and run the following commands from this directory.

```sh
set -eu
out=$(mktemp -d)
export LEAN_PATH="$out:$PROJECT/.lake/build/lib/lean:$PROJECT/.lake/packages/Cli/.lake/build/lib/lean"
"$SDK/bin/lean" -DwarningAsError=true -DmaxHeartbeats=200000 -j1 -o "$out/Output.olean" Output.lean
"$SDK/bin/lean" -DwarningAsError=true -DmaxHeartbeats=200000 -j1 Audit.lean
python3 check.py "$PROJECT/.lake/build/bin/patchelf" ../../../tests/no-rpath-prebuild/no-rpath-i386
```

## Join with production insertion

`insert_to_destination` composes the actual class branch with the destination action. Its source read yields a buffer in the incoming IO world. The class view observes no path, the existing insertion returns bytes, the production source parser accepts the input, and the production validator accepts the output. Under those premises the real `flagFile` acts in the post-read world by logging and writing exactly the returned bytes with the mode sequence above. These hypotheses include construction and validation success. Deriving both from useful source conditions remains a separate obligation. [Joint theorem](InsertionOutput.lean)

`parse_insertion_output` produces the branch's exact argument structure, including its singleton input file array. The `dispatch` lemma records the executable's Boolean choice between flag mode and the legacy subcommand table. Lean CLI defines `applyExtensions` as a partial function. Its routing decision stays explicit in the kernel theorem; the binary controls exercise the actual choice. With the same request bytes `$ORIGIN/lib` and source hashes used by the insertion observer, the installed AArch64 `true` and `apt` produced byte-for-byte identical outputs in both replays. The existing, new and failed-chmod controls above also passed independently for each. [Source and output hashes](observer-controls.json) · [Production dispatch](../../../lean/Patchelf/Main.lean)

To check the joint theorem, use the same `out`, `SDK`, `PROJECT`, and `LEAN_PATH` as in the commands above. The sibling proof is pinned independently of this branch.

```sh
git show b40bb7ab41c38599990482168aaa41186e2b78de:research/production-cli-parity/path-insertion/Insertion.lean > "$out/Insertion.lean"
(cd "$out" && "$SDK/bin/lean" -DwarningAsError=true -DmaxHeartbeats=200000 -j1 -o Insertion.olean Insertion.lean)
"$SDK/bin/lean" -DwarningAsError=true -DmaxHeartbeats=200000 -j1 -o "$out/InsertionOutput.olean" InsertionOutput.lean
```
