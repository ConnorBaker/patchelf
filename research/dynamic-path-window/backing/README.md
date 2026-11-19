# How observing the program headers determines placement

A caller requests removal of a sole leading RUNPATH or RPATH. The ordered DYNAMIC meaning filters out the path and retains the version requirements. A separate, optional observer asks which link-time address glibc selects for the program-header table (PHT) in a non-main AArch64 ELF64 shared object without PT_PHDR. These are independent questions. Changing the caller’s page size can change which layouts realize their conjunction.

The selection follows the LOADs in program-header order. For each, round the file offset and virtual start down to the page and the end of the file-backed virtual extent up. If that mapped file interval contains the **entire** PHT, the corresponding link-time address is a candidate. The first nonzero candidate wins. The experiment fixes the load bias at zero for reporting link-time addresses. It excludes heap fallback, and assumes successful mapping when interpreting loader phases. [Construction of LOAD intervals](https://github.com/bminor/glibc/blob/ef321e23c20eebc6d6fb4044425c00e6df27b05f/elf/dl-load.c#L1095-L1146), [ordered postprocessing](https://github.com/bminor/glibc/blob/ef321e23c20eebc6d6fb4044425c00e6df27b05f/elf/dl-map-segments.h#L137-L156), [selection rule](https://github.com/bminor/glibc/blob/ef321e23c20eebc6d6fb4044425c00e6df27b05f/elf/dl-load.h#L86-L98), [bias and fallback](https://github.com/bminor/glibc/blob/ef321e23c20eebc6d6fb4044425c00e6df27b05f/elf/dl-load.c#L1288-L1307).

## November 18 placement baseline

The recorded source hashes and case counts in [the baseline results](results.json) cover the November 18 writer. The [November 19 owner-selection experiment](selection/README.md) gives the successor writer, runtime interpretation theorem, costs and counterexamples.

## Derivation

Keep the RW LOAD at the same virtual address and append its edited file initializer. Let E be source file length, H the unchanged file offset of the PHT, P the page size and A the LOAD alignment. Among destinations s with s ≥ E and s congruent to the virtual address modulo A, the ordinary minimum can still put the **rounded** beginning of the RW mapping before H. A sufficient condition to exclude this earlier LOAD from PHT selection is floor(s/P) > floor(H/P). The least s satisfying all three constraints is the first congruent address at or above max(E, (floor(H/P)+1)P). Both granules are positive. The arithmetic theorem allows them to differ. The writer requires the page size to divide the LOAD alignment. Selection equivalence also depends on the other LOADs. Other layouts and other caller observations can admit a smaller minimum. [Placement proof](AfterHeaderPage.lean), [connection to ordered LOAD selection](PHTAfterHeaderBridge.lean).

The source is 131,636 bytes, H = 131,072, A = 65,536, the RW virtual address is 126,976 and its file initializer is 4,128 bytes. Its original backing overlaps the rounded RX mapping. Separating it allows the inactive prefix to retain the RX bytes. The writer changes the offsets in the referencing headers and keeps the source NOBITS offset. File bytes for NOBITS are never copied on behalf of that section.

| Page | Minimum body destination | Destination excluding RW from PHT selection | Required output length with exclusion |
| ---: | ---: | ---: | ---: |
| 4,096 | 192,512 | 192,512 | 196,640 |
| 16,384 | 192,512 | 192,512 | 196,640 |
| 65,536 | 192,512 | 258,048 | 262,176 |

At 64 KiB, the smaller layout changes the selected link-time address from 196,608 to 65,536. Both addresses designate the current table bytes on the corresponding output. In a separate observation, 166 previously zero bytes in the last R mapping’s padding become nonzero. The larger layout preserves those bytes. Both layouts retain the original first RX page. The two old active-PHT checks accept both layouts. The literal role and section contracts reject both, with exactly two observed non-LOAD offsets and six observed section offsets changing. Under the earlier Python realization the NOBITS offset changed as well. Its meaning as zero-filled storage gives no reason to move that field. [Existing experiment](../README.md), [independent replay](replay.json).

For this fixture, the eight BSS bytes on the source initially project onto nonzero file data and the two outputs initially project onto EOF zeros. The loader zeroes the eight bytes, so their post-zeroing values agree. At 64 KiB the rounded RELRO interval is [65,536, 131,072) relative to bias. The smaller layout puts the selected PHT in that interval. Byte observations of unrounded section contents, initial mappings and post-relocation protection answer different questions. The study used source-derived projections and did not run the edited object in glibc. [Mapping and zeroing](https://github.com/bminor/glibc/blob/ef321e23c20eebc6d6fb4044425c00e6df27b05f/elf/dl-map-segments.h#L139-L180), [RELRO protection](https://github.com/bminor/glibc/blob/ef321e23c20eebc6d6fb4044425c00e6df27b05f/elf/dl-reloc.c#L350-L365).

## Verification boundary

The output type binds the actual source and target readers to RemoveMeaning, the inclusive byte budget and, when elected, the same successful PHT address observation. The allocator proves leastness for its stated exclusion policy. The byte constructor proves bounds, prefix retention outside the header writes, gap zeros and the value of each moved byte. The public reader still validates the actual emitted file. General acceptance of that final interpretation from source conditions, including retained section contents and loader phases, remains open. The original path string also remains in the preserved source prefix on this fixture. In the pinned upstream fixture, removal likewise leaves a raw string, while replacement scrubs the obsolete text. A general cleanup contract must distinguish the operations and live aliases. [Executable contract](ScopedBackingRemoval.lean), [actual byte construction](IsolatedLoad.lean), [exact CLI cases and local build counts](results.json).


The checked mode requires an address selected from a LOAD. Moving just the source PHT to file offset 81,920 gives a control with no qualifying LOAD at 4 KiB. Glibc has a heap-copy fallback; the address observer explicitly excludes that case. The body-only caller still constructs the requested removal. The initial trial imposed the address observer on that caller too. The control distinguishes the corrected implementations.

The shared fixed-root constructor now feeds both the original Path window and the backing writer. The latter reads the original Boundary once and the final emitted Boundary once. The same source-only computation proves that all shifted bytes in the moved range have their source values and the first-NULL traversal sees the corresponding source tail. Under the tight source profile, preparation succeeds and the actual traversal at the original full fuel returns exactly the source’s decoded rows after the leading one, including proper stopping at DT_NULL. This law concerns the destination calculated from the LOAD. The subsequent [runtime selection theorem](selection/PreparedDynamicHeaders.lean) derives that selection on its stated source profile. [Integrated proof](PreparedTail.lean), [underlying traversal](RelocatedPrefix.lean).

For replay in the frozen project, use the relative paths for the fixture and build directory in results.json. Set LEAN_PATH to the build directory’s imports and run the pinned SDK’s lake from the mathlib checkout, as in the preceding experiment. The portable Python reader takes the same source and the emitted files.

```sh
lake env lean --run "$backing/RunBacking.lean" "$fixture" target.elf 65536 262176 observed
python3 "$backing/check.py" --retain-nobits-offset "$fixture" target.elf
```

The first independent reader stopped at a zero address and counted an unconditional NOBITS check. Source review caught both before publication. The corrected reader skips zero, checks file-backed extents before slicing, and compares the NOBITS file offset only when that policy is elected. A synthetic two-candidate control and four byte mutations exercise these distinctions.

## When the append cost disappears

The smaller and larger bounds above concern a writer that always moves the RW initializer. The original file also admits a direct shift with no growth at 4 and 16 KiB, preserving both the whole selected RX window and the PHT link. At 64 KiB that shift changes 89 RX bytes. After separation at 64 KiB, inserting RUNPATH `/example` into the vacated capacity and removing it in place restores the exact 262,176-byte file, including its RX projection. This is a test of the same requested and retained meanings across two layouts.

The `observed` caller implements that distinction. Its retained observation is the selected PHT link and the entire rounded, fully file-backed projection of the unique flags-5 LOAD, including its virtual start, width and bytes. When the write interval misses that projection and the input fits the budget, it tries an in-place edit. Otherwise it uses the shared separate-backing constructor. It checks the final interpretation once. On the original source it emits 131,636 bytes at 4 and 16 KiB and 262,176 at 64 KiB. On the restored, already-separated source it uses the existing 262,176 bytes at 64 KiB. It rejects the smaller budget at 64 KiB and a source without a nonzero selected PHT address. The disjointness test is sufficient for preserving those file bytes with fixed geometry. The final interpretation still checks the selection and other promised meanings. [Executable observer and caller](ObservedRemoval.lean).

Three further controls read the complete expected tail directly at byte 258,048. On the unmodified output the full Boundary also selects that offset. Restoring just the old PT_DYNAMIC offset causes a virtual/file extent disagreement. Restoring just the old SHT_DYNAMIC offset makes the section and program starts or terminated capacities incompatible. These controls keep the row bytes fixed and isolate the missing selector proof. [Actual reader diagnostic](SelectorControl.lean).

## Cost and decision

The following physical Lean source counts include proofs colocated with their executable definitions. Each file appears once. The separate diagnostic checker is Python.

| Research source group | Lines |
| --- | ---: |
| shared fixed removal | 46 |
| byte construction and allocator | 278 |
| observation and public operation | 196 |
| backing cli | 16 |
| standalone proof or diagnostic | 438 |
| modified original caller | 124 |

The original Path CLI import closure grows from 13,190 to 13,233 physical lines. The new backing CLI closure has 11,573, with a narrower operation contract. The research adds evidence and a shared removal definition. It has yet to reduce the size of the port. The construction and diagnostic programs together were checked against 5,225 original transitive compilation bindings across 129 project modules. The existing project dependencies were reused under that check. [Per-module counts and verification roots](results.json).
