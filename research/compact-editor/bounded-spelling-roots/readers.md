# Reading a bounded name on source and staged files

A reference selects a word and a string table. A complete word yields an index. An in-range NUL in that consumer's pool yields a byte string. The runtime dependency list, the substitution solver, and the ordered role reader now use this same composition of `Option.bind` and `Indirect.spelling`. The role reader retains order and duplicates with `List.mapM`. Every public endpoint still elects its own pool. The source indexes a `ByteArray` directly. The staged `View` gets each byte of the word through its existing one-byte window. [Consumer](../../../theory/ElfTheory/NeededRead.lean) · [Solver](../../../theory/ElfTheory/NeededPool.lean) · [Role observations](../../../theory/ElfTheory/VersionOwners.lean)

The Lean replay compares the old definitions from `39781ddd6` with the actual public readers on every input. Source reference, runtime dependency list, solver read and file observation agree by definitional equality. For arbitrary staged views, `oldNameV_eq` handles truncated words and `oldObsV_eq` carries the equality through the elected layout and the complete ordered role list. The final source-to-observation theorem in the production path still elects fresh roots on the output. Within each input, two source callers and one staged caller reuse a layout the same reader just elected. [Kernel replay](BoundedReaders.lean) · [Original and staged acquisition](../../../theory/ElfTheory/TableReplacement.lean) · [Addition staging](../../../theory/ElfTheory/Addition.lean) · [Source-to-output theorem](../../../theory/ElfTheory/VersionEdit.lean)

A four-byte view in the replay returns zero for each single-byte read and `[1,0]` for the two-byte word window. It holds `A\0` in its pool. The public reader therefore returns `A` while reading the word in one window would select the empty suffix. On a short word, obtaining the pool before checking the word also adds a potentially large read. The shared reader defers the table until a successful word. Its generated C branches on `viewWord` before calling `View.area`. The dependency-only reader still extracts its shared pool once before its `List.mapM` loop. [View type](../../../editor/Editor/Header.lean) · [Counterexample and truncated-word benchmark](BoundedReaders.lean)

## Replay

From the repository root, with the pinned Lean toolchain on `PATH`, a C compiler, GNU readelf and native Linux CPU affinity support, run the following. Select a CPU available to the current process. The recorded AArch64 run used CPU 14 and Lean 4.36.0-rc2. The driver compiles the kernel checks, reuses the ordinary package's link inputs, builds the versioned DSO and removes its private temporary directory after timing. [Driver](reader-bench.py) · [Package builder](../../../theory/tests/needed_version.py)

```sh
lake -d theory build patchelf-theory
python3 -B research/compact-editor/bounded-spelling-roots/reader-bench.py --cpu 14
```

The DSO had 67,728 bytes and SHA-256 `a2090dcb854d500a51b9e7eea3816cd0524a2a987dd4efa7b83f57c16909948b`. Four role observations per iteration were verified. A one-byte identity write makes the staged source use the ordinary write schedule on exactly those bytes. The double-election controls consume the original layout as well as the names. The driver varies the order across seven trials and prints median process CPU milliseconds and the range. Timing includes process startup and loading the DSO. These timings describe the tested selectors and package.

| Native call | Iterations | Prior CPU ms | Shared CPU ms |
| --- | ---: | ---: | ---: |
| Successful direct source word and name | 250,000 | 60.55 | 53.83 |
| Successful staged word and name | 250,000 | 181.88 | 184.32 |
| Truncated staged word, 67,728-byte pool | 250,000 | 11.59 | 12.33 |
| Full public source reader | 1,250 | 121.61 | 121.57 |
| Full staged reader | 1,250 | 138.01 | 128.99 |
| Source election followed by role observation | 1,250 | 234.09 | 119.51 |
| Stage election followed by role observation | 1,250 | 249.15 | 125.79 |

Passing the direct source through the unmodified window-based byte getter took 113.65 ms for the same 250,000 successful words. The shortest and longest single-source trials varied from 52.99 to 131.02 ms in the prior configuration and from 52.77 to 70.23 ms in the shared configuration. The double-election source ranges were 230.38–287.03 and 117.84–140.77 ms respectively. The corresponding staged ranges were 241.71–276.44 and 121.85–138.28 ms.

## Maintained cost

Against the 38 Lean modules in the ordinary `39781ddd6` link response, this change in isolation takes 4,944 lines / 256,585 bytes to 4,945 / 257,254, including the production proofs. A textual control reusing the three elected layouts directly with the previous `observeRef` and `observeRefView` takes 4,945 / 256,858. The extra 396 bytes in the shared version provide a single bounded-name interpretation and ordered role traversal. Eliminating repeated ELF elections accounts for the combined timing improvement. This change preserves the original admitted requests. [Elected layout and its observation](../../../theory/ElfTheory/VersionOwners.lean)
