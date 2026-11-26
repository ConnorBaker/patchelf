# One string pool supplies RUNPATH and section names

The [archived AArch64 DSO](../../design-audit/architecture-reassessment/shared-format-construction/actual-run-bridge/owner-view-fixtures/null-row-zero/source.so) uses section 5 for both its runtime string table and its section names. Both designate 302 bytes at file offset 70080. We exercised two inputs derived from this DSO. The second changes only the original RUNPATH operand at 65160 to select the existing spelling `.dynamic`. [Fixture provenance](../../design-audit/architecture-reassessment/shared-format-construction/actual-run-bridge/owner-view-fixtures/ROOT-ACCEPTANCE.md)

| Original index | Requested spelling | Bounded one-write result | Selected command at `816c2a5c4` |
| --- | --- | --- | --- |
| 87, `$ORIGIN/versions` | `$ORIGIN/new` | All 21 section names survive. | Refuses, leaves destination intact. |
| 244, `.dynamic` | `.z` | Section 14 is renamed to `.z`. The named DYNAMIC reader loses its root. | Refuses, leaves destination intact. |

In both cases the independent write keeps the path word and uses the existing terminator and `fillPath` padding convention. A fresh process loads the DSO, resolves `dep@V1` and calls `answer()`. The provider returning 31 produces 65 before the edit. The provider returning 79 produces 113 after it. Executing the new code and reading back the requested path therefore miss the second file’s lost section name. Conversely, preserving the entire section-name table rules out the first write although all the section names agree. At `816c2a5c4` the labels query fetched that entire table. [Named election](../../../theory/ElfTheory/Removal.lean#L29-L45) · [Bounded fill](../../../editor/Editor/StringPool.lean#L94-L107)

The bounded section-name reader admits both requests. At index 87 it emits the independent one-write result. At index 244 the old pool still contains `.dynamic` at offset 70324. The new pool at offset 1340 supplies `.dynamic` at index 244 and `.z` at index 302. Both outputs remain 70382 bytes, preserve all section names and print their new path. Pinned upstream also succeeds on both requests. On the second it renames section 14, and its own next `--print-rpath` exits 1. On all four successful calls the extra `--print-rpath` on SET prints the original path and leaves the resulting bytes identical to bare SET. [Section election](../../../theory/ElfTheory/LinkedOwners.lean) · [Pinned upstream](https://github.com/NixOS/patchelf/blob/2b4b49d36b62690860414dd127f567be4f1f3208/src/patchelf.cc)

The [replay](replay.py) reads the section labels and dynamic names afresh, lists all original labels, and reports every changed label. It compiles the two providers with the system C compiler and runs in its own temporary package directories. Run from the repository root on native AArch64 Linux with glibc and the selected editor built.

```sh
python3 -B research/compact-editor/bounded-spelling-roots/replay.py --editor theory/.lake/build/bin/patchelf-theory --require-success
# On the pinned C++ binary, use --upstream to check its distinct subsequent print.
```

| Artifact | SHA-256 |
| --- | --- |
| Baseline editor at `816c2a5c4` | `eb1cdf44005615de2a39983357e77b4baad186c2dee33a7da15154ed54c82142` |
| Input at 87 | `8bd245f9a97429ed37b754ed019e5335369893df60b76612bf4ee5833b2a81f1` |
| One-write output at 87 | `09c89150a9ebc0f99991365569df9f12f23cee8dfa5943c5a6b19eabf81ea1e2` |
| Input at 244 | `2d8ed58e52953676eef3d5e823ff869c898a4ab220628cc6c0e8471d780c11e1` |
| One-write output at 244 | `2fdb81c17f01e5bb9fde730af62cfdfd074f37e35869b33e57d9c37261053c9d` |

## Can original name footprints imply the public fitting equation?

Run `cd theory && lake build patchelf-theory && python3 ../research/compact-editor/bounded-spelling-roots/original_fitting.py` with the pinned Lean toolchain on PATH, a native GNU ELF compiler, `readelf` and Python. The script compiles the research proof and versioned ELF package in a temporary directory. It checks that the actual public CLI emits the same bytes as the file determined by the theorem. [Source certificate](OriginalFitting.lean) · [Native replay](original_fitting.py)

The named and section-linked string tables must elect the same physical area as the runtime table obtained from DT_STRTAB, DT_STRSZ and the applicable LOAD mappings. The source supplies a complete bounded pool and its last NUL. Preserving just that last byte keeps the pool readable while the interior changes. On AArch64 the 76-byte table starts at 632, and the RUNPATH at index 59 is its final entry. The one write therefore covers the table’s final NUL at 707 and assigns zero to it again. A disjointness requirement would exclude this successful edit. Each NEEDED and SONAME at its original index contributes the bytes through its own first NUL. Comparing the proposed write at the intersections with those ranges preserves every original name in order. The source also retains the original DYNAMIC, directory reads and independently enrolled subscribers. These conditions suffice for the actual first branch of SET to emit the one fitting write. The qualifier makes no name or pool query on the scheduled output. [Original geometry and implication](OriginalFitting.lean) · [Ordered name transport](../../denotation/tests/StableRoles.lean)

At `7670e2ba7` the same-mode certificate also reads the original named and mapped Nix resolution notes. Both must be absent. The proposed write must agree with the original bytes wherever that original note query read. The query’s locality law then implies that the emitted file still observes absence, so the source certificate need not inspect the emitted ELF. The native chooser evaluates the two note meanings directly on a scheduled view. This admits a shared section-name table whose bytes change outside its elected labels. On a separate DSO a path coincides with a mapped note owner. Changing that spelling from `NopeX` to `NixOS` at its old address would construct a live descriptor. The ordinary command picks another representation, and repeating SET on the published DSO succeeds. Removing the segment leaves the same spelling writable at its original index. A second request, `Other`, did change this foreign owner at `7670e2ba7` while leaving both cache readers empty. At `f148ce904` the path setter preserves the independently read section and segment note payloads, including padding and compatible mapped backings. The original-only certificate frames the corresponding source query. [Source implication](OriginalFittingSource.lean) · [Mapped-note fixture and subsequent operation](mode/original-conversion.py)

A first experiment required every NEEDED and SONAME footprint to appear in the fitting slot’s existing keep list. That condition refused the working GNU package below. In the AArch64 replay the two NEEDED footprints at file offsets 651 and 661 appeared in the keep list. The eight bytes of the SONAME at 673 were absent. All three intervals passed the actual before/write intersection comparison. The underlying reference enumeration includes NEEDED, search paths and owners. The corrected certificate obtains the SONAME spelling from tag 14 and compares the actual footprint to the proposed write. The original-only certificate proves sufficiency on its shared-pool source domain. The public implementation still checks its projected pool. [Reference acquisition](../../../theory/ElfTheory/NeededRead.lean) · [Public admission](../../../theory/ElfTheory/Addition.lean)

| Observable | Original | Derived and public CLI |
| --- | --- | --- |
| RUNPATH | `$ORIGIN/original` | `$ORIGIN/z` |
| Ordered NEEDED | `libdep.so`, `libextra.so` | same |
| SONAME | `kept.so` | same |
| Import and version owner | `answer@PACKAGE_1`, `libdep.so` | same |
| Running `call()` | 33 | 81 |


## Label equality, read footprints and cost

At `88c50dad0` the section-reader equivalence covers every byte array, header, section array, requested name and missing-section error. It preserves the first elected section or the original error. One test puts a proposed index at the final NUL of a four-byte table. An early boolean expression still executed its monadic fetch past the end. The nested branch now skips that fetch. The empty-table case also skips the terminal-byte probe. [All-input proof and exact traces](LabelElection.lean) · [Indexed-name equivalence and timing controls](readers.md)

A [bytewise comparison](bytewise-labels.patch.gz) against `816c2a5c4` reads each traversed name in full and changes the shared resolution-note reader. Its binary `4adece8b` passes both native witnesses. The selected implementation preserves the original resolution-note reader and errors. Its public operation can choose another placement when a section name needs the old bytes. [Original-source package](original_fitting.py) · [Ordinary choice](../../../theory/ElfTheory/Addition.lean)

The measured editor is 5,499 physical lines, including 5,089 reachable and the 120-line publication adapter. The compiled research proof and checker of original geometry add 240 lines across `OriginalFitting.lean` and `StableRoles.lean`, giving 5,739 at that guarantee. The separate 150-line label-equivalence audit and 117-line bounded-reader equivalence/benchmark are outside those counts. The ordinary suite stays at 18 passes, 48 failures and 9 skips. All 22 maintained replays passed. [Complete measurement and binary-bound receipt](../../../theory/tests/upstream-suite.json)

Counting the extra 62-line test of both role assignments brings all five Lean research modules for this comparison to 569 lines, or 6,068 including the editor. The [subsequent mode experiment](mode/README.md) adds a separate 52-line Lean comparator.
