# Native cost of sharing the first-DT_NULL computation

**Keep this implementation as a research comparison.** The shared traversal saves 37 physical lines in the source-qualified public command proof cone, including six production lines. Its native cost depends on the consumer that elects the rows. At 32,767 live records the ordinary path reader took essentially the same time through PT_DYNAMIC and 16% longer through SHT_DYNAMIC. Three separately linked comparisons reproduced the distinction. [Source, all-input compatibility and complete caller costs](../README.md)

| Native operation | Input | Baseline | Iterator | Paired new/old median [IQR] |
|---|---|---:|---:|---:|
| Strict dense row reader | Immediate DT_NULL, capacity 32,768 | 143 ns | 193 ns | 1.351 [1.340–1.377] |
| Strict dense row reader | Three live rows, capacity 32,768 | 432 ns | 542 ns | 1.254 [1.193–1.296] |
| Strict dense row reader | 32,767 live, then DT_NULL | 2.720 ms | 3.180 ms | 1.174 [1.155–1.199] |
| Ordinary path reader, PT_DYNAMIC | 32,767 live, then DT_NULL | 7.302 ms | 7.351 ms | 1.003 [0.980–1.030] |
| Ordinary path reader, SHT_DYNAMIC | Same 32,767 live records and stop | 2.878 ms | 3.327 ms | 1.159 [1.155–1.172] |
| Ordinary path reader, SHT_DYNAMIC | 32,768 live, missing stop | 2.741 ms | 3.199 ms | 1.173 [1.154–1.184] |
| Ordinary path reader, SHT_DYNAMIC | Three live rows, capacity 8 | 6.811 μs | 6.822 μs | 1.003 [0.982–1.021] |
| Ordinary path reader, PT_DYNAMIC | Real decoy1541 setter output | 47.27 μs | 47.08 μs | 0.997 [0.990–1.006] |

The table gives median thread CPU time per read and includes the cost of consuming its result. Ratios pair adjacent old/new processes by round and summarize six ratios per synthetic case and ten on the real file. The full record includes wall times, each side's quartiles, strict and permissive sections, and the stored reader used by the PT_DYNAMIC printer. An interquartile range characterizes trial variation. [Complete statistics](statistics.tsv) · [Raw symmetric runs](same-codegen.json.gz) · [Raw release-object comparison](original-Lake.json.gz)

## What ran

The baseline is the 4a467e7f production source. The candidate aae57427 changes two production files on that parent. Each native harness imports Patchelf.Elf.PrintedRunpath with Lean 4.29.1 and the production SDK's clang options (-O3 -DNDEBUG). The first comparison took the baseline's already built production objects. The second recompiled all seven affected modules with identical package naming and compile flags on both sides. Four identical lower objects remained shared. A preliminary link that mixed two package naming schemes failed with unresolved symbols and produced no measurement. The successfully matched binaries in the second run are 04531f67… and cc96ce5c…. The compiler, object hashes, CPU, executable hashes, generated C loop and native call instructions are recorded. [Build provenance](provenance.json) · [Native build](build.py)

Each run covered 16 combinations of capacity and termination (0, 8, 512 and 32,768 cells with immediate, early, late, missing and fractional last records where applicable), four reader policies, and 16 additional public section-backed cases over the same rows. The generator supplies actual ELF program and section declarations, mapped bytes and a selected string. For positive path reads it alternates independently expected alpha and bravo. The section control replaces the PT_DYNAMIC header and adds an SHT_DYNAMIC with the same row bytes and linked pool. Every expected row count, first value, last tag, path and exact error was checked. A zero-file-size PT_DYNAMIC invokes the section path. A first DT_NULL without DT_STRTAB or DT_STRSZ makes the mapped public reader reject despite successful empty row decoding. Both native readers finished the 32,767-live printed case. The historical deep-stack failure belonged to the interpreted run. [ELF generator](fixtures.py) · [Section intervention](linked.py) · [Expected observations and trials](trials.py)

A pinned AArch64 performance core ran alternating AB and BA process pairs in a deterministic, shuffled case order. File reads and fixture construction happened before timing. Within each process the first of three repeated blocks warmed the reader. The measured loop called the ordinary pure PrintPath.read, PrintPath.runtimeRows or Format.rows, then consumed a checksum of the result. Native disassembly confirms a call within the loop. Positive print outputs, representative row values, and diagnostics all contribute to the checksum. The real-file pair also ran through the frozen ordinary CLI and printed distinct GLIBCXX_3.4.32 and GLIBCXX_3.4.37 byte strings. Reading the same fixture in the timed loop measures the reached pure print implementation, excluding process startup and filesystem IO. The high host load motivated recording both per-thread CPU time and wall time. [Actual timed program](NativePrefix.lean) · [Clock](clock.c) · [Real source control](real.py)

A third run used the checked-in reproduction scripts from a fresh directory. Its 16 generated C sources matched the symmetric trial byte-for-byte. All 2,940 block checksums matched. Fresh relinking gave a 14.1% section-backed penalty on the 32,767-live workload (paired IQR 13.6–14.7%). The real-file PT_DYNAMIC path remained within measurement variation. These measurements apply to this source, SDK and CPU. [Clean replay](portable.json.gz)

## Reproduction

Supply the built parent Lean directory, candidate source Lean directory, pinned SDK root and a fresh output directory. The original product's Lake traces supply its optimization and link flags. Select an available core on the test host. The final command takes the original published decoy1541 set output and the baseline normal patchelf executable.

    python3 build.py "$parent_lean" "$candidate_lean" "$sdk" "$output"
    python3 fixtures.py "$output/fixtures"
    python3 linked.py "$output"
    python3 trials.py "$output" "$core"
    python3 trials.py "$output" "$core" --linked
    python3 real.py "$published_decoy1541" "$output" "$core" "$parent_binary"
