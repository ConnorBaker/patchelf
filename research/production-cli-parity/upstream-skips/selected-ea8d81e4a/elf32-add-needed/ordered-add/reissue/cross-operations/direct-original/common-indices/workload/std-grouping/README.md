# Stable grouping for the dependency index solver

Keep the selected solver for now. Both order-preserving alternatives give exactly the old result on every input. They cut the time for a large isolated solver call, but the ordinary package command does substantial work before and after grouping. The matched whole-command trials below give no consistent improvement. The two patches are available independently on product `912e9c71f720acba80fd6ded84fa51b76ca7d18b`.

## What the library preserves

Lean 4.29.1's `List.groupByKey` in `Std/Data/HashMap/Basic.lean` folds from the right and pushes each value onto the front of its key's list. `Patchelf.CLI.NeededIndex.bucket` proves that looking up a row address gives the original filtered list, including duplicate demands and their order. That order matters because the first role supplies the indices that `choose` tries after the old index. Both alternatives preserve the outer key order as well.

| Implementation | Physical lines in Main source cone | How first-seen key order is preserved |
|---|---:|---|
| 912 | 34,177 | Existing `eraseDups`, then a full input filter per key |
| grouping.patch | 34,178 | Existing `eraseDups`, then one bucket lookup per key |
| fast.patch | 34,182 | Hash-backed membership and reversed first-seen key accumulator, then one bucket lookup per key |

All three have 146 project modules and 343 direct edges. Both complete Flags alternatives compile using the existing production import list. The fast implementation uses `Std.HashMap Nat Unit` for membership. The tentative `Std.HashSet` version needed an explicit runtime import under the production module system, even though an ordinary `#check` found it.

`exactSolve` and `fast_exact` prove equality of the actual `Except String Words`, including the first error, original row word sequence and every encoded byte. Consequently, the existing `DynamicRows.write` receives identical words for all input formats and protection spans. This transports any prior useful-source implication through this solver call without an extra source premise. The mixed shrinking branch still calls `firstWord` directly. The normal patches' bodies were compared with the proof definitions by `rfl` inside the corresponding product module environment. The comparison sources are 32 lines for Bucket and 41 further lines for Fast, including their executable comparators. Their union with the original Main is 34,250 lines. They are outside both proposed production patches.

Iterating the HashMap's keys directly changes the result. On the split package, it writes all seven accepted words in a different order and the licensed output bytes match. But in the two-cell ELF32 trial, an empty offer at address 0 and an unrepresentable offered index at address 8 fail differently. The old order [8, 0] reports the out-of-range value field. Hash enumeration reports “no common dependency index”. Hence matching a successful image cannot establish this replacement's all-input relation. [Exact solver results](solve.log)

## Ordinary calls and cost

The input is the earlier split i386 package (SHA-256 `d99f306a0c516c785c321cc0ba5cf58e4f32778d43e29ec88bec0c146f4e6226`). Its linked and mapped name pools differ. Ordinary `--replace-needed libbar.so libfoo.so --output DEST SRC` emitted the previously recorded 8,328 bytes (SHA-256 `20226da76f1f50c158e2ae6ba0ce71b380b0d0e443c6440f3baed92327cf030b`). Larger source controls prepend 32, 128 or 256 genuine libc NEEDED entries between the end of the declared GOT and the original start of DYNAMIC, reusing bytes in the writable mapping; section and program headers bind the expanded table. The original table rows keep their addresses. The computed files also match the independently generated expected images byte for byte. The fixed cursor keeps its own source table. Its successful, separate election is checked on each original. These larger constructed cases exercised the real CLI and its file readers; no guest loading measurement was made for them.

Each control first rejects the identity through `checkDependencyRequest`, then the actual `dependencySlots` output passes the ordinary selector. Separate full `runFlags` calls parse literal flags, reopen the original and write the output file. Times below are process CPU milliseconds per whole command on one shared host, using Linux clock ticks around the batch, two measurements for each tier in forward then reverse order. Batches had ten commands on the original and four on each larger source. [Source admissions](reached.log) and [timing with elapsed times and file digests](timing.json)

| Extra NEEDED rows | Offers / distinct slots | Candidate indices already constructed | 912 | +1 line | +5 lines |
|---:|---:|---:|---:|---:|---:|
| 0 | 15 / 7 | 46 | 49, 61 | 52, 48 | 50, 47 |
| 32 | 111 / 39 | 6,702 | 82.5, 75 | 90, 82.5 | 80, 75 |
| 128 | 399 / 135 | 100,398 | 190, 192.5 | 232.5, 195 | 197.5, 195 |
| 256 | 783 / 263 | 397,358 | 447.5, 805 | 425, 592.5 | 430, 440 |

The isolated VM test used 4,096 distinct slots, each visited twice with three offered indices. In one run the old solver took 6.87 s, the +1 version 0.274 s and the +5 version 0.132 s. The old filter alone performs 33,554,432 key comparisons there. The +1 alternative keeps quadratic first-occurrence deduplication, while the +5 version uses hashed membership. Neither speeds the construction of the option lists, the final license check or the reopened dependency/retention readers. These trials used interpreted product modules. The small tested patch remains a potential optimization for callers with large measured grouping costs.

## Replay

Supply the flat source-and-compiled-module tier for exact 912 and the 4.29.1 SDK bin directory to `python3 replay.py TIER SDK_BIN`. The script checks all 146 source/facet sets and 343 direct bindings, compiles the two alternative Flags modules in temporary trees, checks both proof modules and executes the original and larger controls. It uses the two compressed split files from the common-indices experiment and generates the larger originals and expected outputs independently from those files. It requires Linux, Python 3 and GNU patch. [Parent workload and fixture provenance](../README.md)
