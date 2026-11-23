# Stopping the DYNAMIC reader at its first NULL

Revision `180ed9b8b5a6527217601eea9a3f1c13ed440940` decodes each physical DYNAMIC cell at its ordinal, including the value word of the first NULL. The previous implementation advanced a byte cursor in the original buffer. Isolating the cell makes the source proof of decoding a relocated prefix use the library's extraction and append laws. The public constructor still establishes success of the actual DEBUG insertion and the fresh prefix on the emitted file from the original active records, a licensed spare and any whole dormant suffix.

For every byte array, ELF class and byte order, `Editor.Dynamic.same` equates the complete new `wordsIn` result with the previous implementation, including errors, ordered rows and the final NULL value. The eager alternative constructs the whole ordinal list before using `findIdx?`, `take` and `mapM`. Its own kernel-checked public source theorem has the same hypotheses and conclusion. The separate arbitrary-input equivalence proof covers the selected ordinal scanner and the original cursor. [Equivalence proof](Equal.lean) · [Source theorem](../../../../editor/Editor/DynamicPrefixProof.lean)

| Physical lines at equal public source scope | Dynamic | Public proof | Main's full Lean imports including Main | Main + 33-line C writer + public proof |
|---|---:|---:|---:|---:|
| Previous cursor | 1,084 | 186 | 2,319 | 2,538 |
| Streaming ordinals | 1,087 | 164 | 2,322 | 2,519 |
| Eager ordinal list | 1,086 | 156 | 2,321 | 2,510 |

These totals charge all maintained runtime lines and the public proof exactly once. Each variant also shares the 16-line Lake configuration. The 70-line old/new equivalence certificate belongs to this comparison. Its literal old scanner and proof are unnecessary at runtime. The list proof uses stock `List.range_add`, `List.findIdx?_append`, `List.findIdx?_eq_some_iff_findIdx_eq` and `List.take_append_of_le_length`.

The isolated VM reader averaged 1.26/0.68/2.84 ms per lookup for previous/streaming/eager on 4,096 declared rows with the first row NULL. With the last row NULL the values were 28.21/29.00/42.39 ms. On 1 MiB with the first row NULL they were 8.92/10.20/22.09 ms. The eager reader spends time constructing cells the caller never consumes. The streaming implementation still extracts a small byte array for each active cell. [Reader probe](Bench.lean)

## Full native command

GNU ld produced shared objects with the specified spare DYNAMIC capacity. Each real invocation inserted DEBUG in front of the ordered original rows, retained the terminal value 0x5a5a and left subsequent dormant bytes unchanged. The independent byte oracle compared the complete published file after every command. Native AArch64 SHA-256 digests were `0339f07d8b2be6bb12ca86681222bc1e304a9fd3e68c01bf0f7e92d4b734cc3e` for the previous implementation and `8a138ee659df3dda9c81603d49f6b13427ebbed90801188f9fae8409a9f3038a` for streaming. The former was reconstructed by rebuilding five affected Lake targets. [Workload and oracle](bench.py)

| Declared bytes | Original rows through NULL | Output SHA-256 prefix | Previous → streaming, median ms (13 pairs, same CPU) | Previous → streaming, median ms (7 pairs, unrestricted) |
|---:|---:|---|---:|---:|
| 144 | 7 | bce3c407c942 | 2.98 → 2.90 | 6.67 → 3.17 |
| 1,048,688 | 7 | 5178be032e76 | 8.01 → 7.87 | 12.46 → 11.07 |
| 1,048,688 | 16,391 | 621de9e25123 | 19.26 → 20.12 | 30.76 → 34.57 |
| 1,048,688 | 65,535 | 63234d2397f3 | 55.32 → 58.68 | 64.47 → 73.50 |

These are alternating whole-process measurements, including reads and publication, under concurrent host activity. The highest-active case cost 6% more on one CPU and 14% more without affinity. No equivalent slowdown appeared with seven active rows at the same declared size. These timings bound the measured engineering tradeoff on the tested machine.

## Replay

Use the AArch64 GNU fixture toolchain and put the pinned Lean 4.29.1 SDK on PATH. The first command regenerates the sources from the Git revision and the two compressed comparison patches, elaborates the same public proof on all three and fresh-kernel checks each. Its optional `--reader-timings` executes the isolated reader probes and prints microseconds per lookup. The second checks the seven original source controls against the selected executable. The third measures both native commands and verifies their complete files. All create temporary directories and remove them on exit.

```sh
P=research/compact-editor/debug-source/scan-comparison
python3 "$P/replay.py"
python3 "$P/../replay.py" --editor /path/to/streaming/patchelf
python3 "$P/bench.py" /path/to/original/patchelf /path/to/streaming/patchelf --repeat 13
```

To rebuild the native inputs, extract `git archive 180ed9b8b editor` into two independent temporary directories. From the original copy's `editor` directory apply `gzip -dc /absolute/path/to/original.patch.gz | patch -p1`. Run `lake build patchelf` in each editor directory. The command binaries are under `.lake/build/bin`. The selected constructor was also checked on installed Ubuntu libz and zstd. [Installed-source replay](../installed.md)
