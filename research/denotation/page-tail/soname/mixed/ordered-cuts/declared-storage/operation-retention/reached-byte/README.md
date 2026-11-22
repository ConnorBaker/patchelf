# One instruction-selected byte under two loaders

A GNU-linked AArch64 ELF file contains an exported 96-byte object called `_start`, located inside the declared dynamic section. Its actual entry point is elsewhere. The entry code reads a byte from the executable LOAD's partial final page and exits with that value. Giving the second dynamic symbol, `sampled`, size zero drops its payload from a symbol-size-based observer. The instruction and both platform reads still exist. The fixture changes only file byte 304 of the registered width-96 input. [Fixture generator](../../cases.py) · [Prior native and symbol observations](../../README.md) · [Original page-tail experiments](../../../../../../README.md)

For this source, enroll the pair **(instruction-selected virtual address, initial byte)** in each selected process context. Read the current entry address, fetch its instructions from the elected executable mapping and decode their relative address. Elect the data mapping again at that address for each process context. The native glibc probe opens the library, obtains its actual load bias from the link map, and reads that byte in memory. The kernel main executes the four instructions. The glibc probe separately reads the 96-byte exported object and the added provider. Glibc does not execute the library's ELF entry point during this test. [Reader and equations](Reached.lean) · [Native memory observer](guest.py) · [Prior activation design](../../../../../../activated/README.md)

## What the constructors achieve

The original requires Linux main to supply 53 from file offset 2048 and glibc to supply zero at the same virtual address, 0x400800. Linux can retain the file-page tail when clearing a nonwritable mapping fails. Glibc's map-segments path temporarily grants write access to clear the suffix. The gABI describes zero initialization between file and memory extents. All native observations below used Linux 7.0.0-1025-nvidia on AArch64 with 4096-byte pages. [Linux v7.0 loader](https://github.com/torvalds/linux/blob/v7.0/fs/binfmt_elf.c#L388-L428) · [glibc 2.39 segment mapping](https://github.com/bminor/glibc/blob/glibc-2.39/elf/dl-map-segments.h#L114-L180) · [gABI program headers](https://gabi.xinuos.com/elf/07-pheader.html#segment-types)

Both requests use the literal spelling `$ORIGIN/../lib/long-directory-name`. In the neighboring source, the LDRB immediate decreases by one, byte 2047 becomes 71, and the 53 at 2048 remains. Entries below give **Linux process exit / glibc memory byte**. The exported object comparison uses all 96 bytes. In both source families every successful ADD loads the actual provider whose exported integer is 917. [Native and Lean results](results.json.gz) · [Exact experiment](replay.py)

| Realization | Original | Neighbor | Exported object |
|---|---|---|---|
| Source | 53 / 0 | 71 / 0 | Original |
| D111 normal SET-RPATH | 0 / 0 | 0 / 0 | Preserved |
| D111 normal ADD-NEEDED | 0 / 0 | 0 / 0 | Changed |
| D111 ADD with its source byte restored | 53 / 53 | 71 / 71 | Changed |
| Corrected SET-RPATH | 53 / 0 | 71 / 0 | Preserved |
| Corrected ADD-NEEDED | 53 / 0 | 71 / 0 | Preserved |
| Restore only file byte 2048 on native SET-RPATH | — | 0 / 0 | Preserved |
| Upstream 2b4b49d3 SET-RPATH | 53 / 0 | — | Changed |
| Upstream 2b4b49d3 ADD-NEEDED | 53 / 0 | — | Changed |

The neighbor's two corrected outputs contain zero at 2048. A fixed restore there misses the actual read. On the ordinary D111 ADD geometry both process modes consult *one file byte* for this demand, so changing its contents cannot supply distinct values. The corrected layouts retain the original main segment and place the growing data in a disjoint LOAD. Each earlier native file passed structural validation, including the d111 RPATH that damages the actual main read. The d111 ADD also damages the static object. The product's prepared-bytes check and retained checker both accept the corrected outputs unchanged for the respective request. This is a supplied-file check and four finite realizations. [Prepared-bytes caller](Probe.lean) · [Complete enumerated controls](results.json.gz)

SET-RPATH uses the real d111 output as its prewrite layout. For ADD, the fixture constructor combines the actual ordinary ADD tag rows and the disjoint LOAD obtained by the real RPATH edit. It moves DYNAMIC 16 bytes earlier, arranges its numeric rows, and reuses the old string-pool size as an index spelling the retained original RPATH. This preserves the 96 bytes occupied by the exported object. It relocates the old 24-byte all-zero GOT.PLT into the vacated old string table and adjusts the GOT word referencing DYNAMIC. The section covers fifteen whole dynamic records, including inactive storage, and the active program reader ends at its own first terminator. Both readers recover the new leading NEEDED, old SONAME and old RPATH. An earlier attempted layout (SHA-256 `50a435fcffbecce7c70d8311b14e653171d0a93a71126d5c8aeb9b28be8bf399`) passed the native loader and prepared-bytes checks but used a 232-byte SHT_DYNAMIC size. The independent whole-record decode rejected it. The recorded ADD uses 240 bytes and has SHA-256 `cf1f93377f6b5d1207910e0042990c9c27a571d49dbf8e08d9a62f8a1d0ce770`. [Construction and structural checks](realize.py) · [Reader and native replay](replay.py)

## The proved boundary

`Reached.repair src layout` calculates the former file's two requested values and elects the two mappings on a proposed layout. It succeeds when the address matches in both contexts, the proposed main supplies a valid file offset, glibc supplies zero, and the byte lies outside the inputs determining the election. These include the ELF header, both wire tables and the actual 16-byte instruction fetch for each mode. It returns the output bytes *with* a proof that fresh interpretation equals the source in both contexts. `framed` proves that calculating each address and file origin again on the completed file gives the same result. `shared` rules out representing unequal values through one shared origin. The proof has no premise on the completed file. [Constructive result](Repair.lean) · [Frame and value laws](Reached.lean)

The ADD prewrite geometry is an explicit resource supplied by a fixture-specific construction. There is currently no general theorem deriving its availability, the requested rows, provider or full retained object from an arbitrary d111-admitted original. Nor does the four-instruction recognizer cover other AArch64 programs, alternate program tables, architectures, or native 64 KiB loaders. Reusing this particular observer in a public operation requires enrollment only where the original recognizes the sequence, and repeating that same observation on the emitted file. The rest of each operation's contract still applies. A format-level policy preserving more of the mapped image can be compared by looking for an accepted program whose required byte falls outside this recognition scope, and for a harmless change it would forbid. [Product import and native scope](../../normal-native-d11194a45/README.md) · [Reached-load implementation](Reached.lean)

The independent proof and proof-returning application use 148 and 29 physical Lean lines respectively. The caller uses 23 and the inventory audit uses 17. This experiment adds zero product lines. It measures no net reduction in the full editor and proposes no general disassembler requirement. The product build is reused from d111. The script verifies the sources and all four compiled facets of its 145-module Flags closure, elaborates both proof sources under the default resource settings, checks all owned declarations for unsafe code and nonstandard axioms, and invokes the SDK's separate kernel checker. [Proof audit](Audit.lean) · [Bound native build](../../normal-native-d11194a45/main.json.gz)

Reproduce on AArch64 Linux with 4 KiB pages, `cc`, Python 3, GNU binutils and zstd. Supply the d111 native archive, pinned Lean 4.29.1 binary and a flattened source/facet prefix matching the d111 binding ledger. The optional fourth path enables the exact upstream comparison. All experiment files live in one automatically removed directory.

```sh
python3 -IS replay.py /path/to/patchelf.zst /path/to/sdk/bin/lean /path/to/bound-prefix \
  --upstream /path/to/upstream-2b4b49d3
```
