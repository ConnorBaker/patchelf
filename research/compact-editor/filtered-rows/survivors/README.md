# Select the surviving DYNAMIC rows once

On package source `c653274db5ad91c123de0bff535945066ad2c82b`, deleting a dependency or search path asks which original entries survive and in which order. A `DT_POSFLAG_1` is associated with its immediate successor. The new `removeEntries` pairs each entry with that successor, filters the pairs, and projects the surviving entries. Its final neighbor represents the first NULL only for this predicate. The writer continues reading the actual terminal operand from the file. The same ordered survivors now drive the identity decision, the changed writer and its final numeric comparison. The same source and emitted name readers serve both outcomes. A no-op reuses its original readings. [Ordinary patch](removal.patch) · [Lean list operations](https://github.com/leanprover/lean4/blob/v4.36.0-rc2/src/Init/Data/List/Zip.lean)

The kernel checked `DeletionEquivalence.sameRemove` for **every** input byte array, removal mode and list of requested names. Its result equates the two `Except String ByteArray` values, including failure text. The old computation is extracted from the pinned Git source. Only declaration names and private-field notation are adjusted. The public command has two uses of this transformer, inside resolution-note handling. Both still get exactly the same result at that point of each file's action. The fresh verification also checked the 33 registered names. Its source and native are a private comparison against the specified release. [All-input comparison](Equivalence.lean.in) · [Historical source binding](bind.py) · [Public command](../../../../editor/Main.lean)

| Compared cost | Selected | Candidate |
| --- | ---: | ---: |
| Dynamic | 1,878 | 1,853 |
| Ordinary Lean imports of Main | 4,011 | 3,986 |
| Lean with the same registered proof package | 7,210 | 7,185 |
| Including the same package and release support | 7,574 | 7,549 |

The patch adds 30 lines and removes 55. It changes one ordinary module. Main remains 390 lines. The separate migration comparison has 107 template lines, a 25-line historical source collector and 160 materialized Lean lines. Those files are only needed to compare these two revisions. Treating that comparison as a required deliverable for every installation would eliminate the 25-line saving. Of the original 256-line region from `EntryValue` through `remove_repeat`, 81 lines serve row insertion/permission as well, and three define shared `witness_ok`. The local reduction is 25 of the remaining 172 lines. The command-wide reduction is 0.62%. This experiment supplies one achievable size and no general lower bound.

Both ordinary binaries passed the maintained GNU package removal comparisons against pinned C++. Seven outputs, including printed/compound and sequential commands, were byte- and mode-identical between the two Lean editors. The package ran with provider values 17 and 29 after moving its files. Placing the positional flag before the removed dependency discarded the flag. Placing it before a surviving dependency preserved their association. The relocated dependency version filename remained visible after deleting the corresponding NEEDED. An enrolled runtime relocation to a changing numeric operand still refused and preserved an existing destination. C++ accepted that last edit and changed the running read from 24 to 1. This is why deleting the shared temporal and physical checks would reduce the supported guarantee. [Maintained package experiment](../../../../editor/tests/deletion.py) · [Runtime table effects](../README.md)

An installed GNU coreutils 9.4 `ls` with SHA-256 `fd9344759be2490eb7f1053ac1bb52924bc54695c420a973b9875bb60863d427` printed `libselinux.so.1`, `libc.so.6`, and `ld-linux-aarch64.so.1` in that order when asked to print and remove an absent dependency. Both editors returned zero, preserved every byte and the sentinel modification time, and the program still ran. On the private GNU executable with an invalid-UTF-8 filename (byte FF), a removal miss also preserved the sentinel mtime. Adding `--print-rpath --remove-needed libunused.so` and supplying that file followed by an absent raw filename printed the first path, committed its edited bytes, then failed with the exact missing raw filename. Each editor produced SHA-256 `8415f59119577e8283bb9320c780ef1ad9ac9b345527693613300eb04489f686` for the first file.

The existing `timings` function rotates two real native processes through nine pairs per generated table size. Median times in milliseconds at 32, 4,096 and 16,384 extra rows were respectively 4.43/4.16, 15.49/15.38 and 47.51/47.10 for selected/candidate. Every output pair matched. Concurrent builds limit any timing inference. The surrounding historical script also contains an assertion about a bug in its own older comparator. Passing the current editor as that older argument fails the historical assertion. Only the timing function applies to this matched pair. [Timing fixture](../aliases.py)

## Replay

Use Lean 4.36.0-rc2 on PATH and run this from the repository root. The editor uses the Batteries revision in its ordinary proof-package lockfile.

```sh
set -eu
evidence=$PWD/research/compact-editor/filtered-rows/survivors
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
git archive c653274db5ad91c123de0bff535945066ad2c82b editor | tar -x -C "$work"
(cd "$work" && patch --fuzz=0 -p1 < "$evidence/removal.patch")
(cd "$work/editor" && lake build patchelf && ./proofs/check)
python3 "$evidence/bind.py" "$work/Equivalence.lean"
(cd "$work" && export LEAN_PATH="$PWD:$(cd editor && lake -d proofs env printenv LEAN_PATH)" &&
 lean -DwarningAsError=true -o Equivalence.olean Equivalence.lean && leanchecker --fresh Equivalence)
```

The ordinary binary SHA-256 was `5d9fc6f49bd842b539f0569b330b86af32806cca57ff6b5d76a4f60e1424f523` before and `6e8ff65fa28a561f31f2175f8a5f002a07eea1b17d8f6206b66505c949a6ce67` after. The patched Dynamic source hash is `e8c6f310838a644edaa3578421b5833a485148210df174fd017c2246e23558f4`. The exact generated equivalence source hash is `64f784e02a3a5536a93122ca033c437ae75b6aec91cbd80acf4be82007cfbc45`. The three reported axioms are `propext`, `Classical.choice`, and `Quot.sound`.
