# Original swapped-PLT source with a full DYNAMIC and string pool

The original executables have a runtime `DT_JMPREL` that deliberately points at a different ordered table from the named `.rela.plt` section. The runtime table swaps the two provider symbols and returns **22**. The section-described table returns **11**. This finite layout witness sets `$ORIGIN/lib` on each unmodified swapped source and preserves 22. It also exercises the ordinary standalone Lean remover on the actual emitted file. [Fixture construction and previous writer comparison](../README.md) · [Source layout](cover.py) · [Results](result.json)

## What source space actually exists?

Both sources have a 183-byte runtime string pool. Twelve distinct nonempty strings cover every byte, including their first NULs and the initial NUL. The actual readers identify these strings through declared symbols, NEEDED entries, and version provider and auxiliary names. The requested text is absent. Each declared DYNAMIC has exactly its live rows and a single terminator, followed immediately by the GOT. The final eligible interior planner with its extra observation guard set to true refuses both original inputs. Reusing an interior zero span cannot retain these readers and append a row in those same extents. [Original-source checks](replay.py) · [Actual planner invocation](LowReady.lean)

The prior GNU rehome qualifier returns `stale source GOT0` on the NOW-linked original. Its merged `.got` starts at VA `0x1ff88`, but the symbol `_GLOBAL_OFFSET_TABLE_` identifies the actual word at `0x1ffd0` containing `_DYNAMIC`. Setting only that separate first word to the expected old DYNAMIC address moves the diagnostic to its `noPHDR` restriction. On the independently linked lazy source the true GOT word is the first one and that same PHDR restriction is reached directly. The new witness preserves the original `PT_PHDR` and updates the *identified* GOT word. A stripped file without this identifying symbol would require another source for that association. [Existing GNU rehome profile](../../../dynamic-path-window/insertion/placement/comparison/package-version-sequence/README.md)

## The two placements and the actual reads

The RX LOAD ends at file offset `0xd34`. Appending the entire original pool and the requested text there occupies 195 bytes, wholly inside unused source file space. The source RW LOAD has an unclaimed prefix wide enough for all former rows, the new RUNPATH and a terminator. Extending it backward preserves all earlier virtual-to-file mappings. On the NOW source the new DYNAMIC starts at file offset 64,488, VA 130,024, size 464. On the lazy source it starts at file offset 64,568, VA 130,104, size 448. Total file lengths stay fixed.

The writer updates the RX and RW load sizes, the PT_DYNAMIC and GNU_RELRO descriptors, the two affected section rows, the three static-symbol values for these roles, and the GOT word. It preserves the old pool as a prefix, all dynamic tag/value pairs apart from the relocated pool address and size, and all bytes of both competing relocation tables. The nominal GNU_RELRO interval extends backward to include the new DYNAMIC. Its rounded page range and the two LOAD ranges are unchanged at 4, 16 and 64 KiB. Existing code, the entry point, the PHT's address and cardinality, the section-header table position and dynamic relocation sites stay fixed. The finite byte ledger enumerates every changed byte, including 317 on the NOW image and 313 on the lazy image. [Byte runs](result.json) · [Page ranges](page-projection.json)

On each emitted file the saved Lean reader starts again at the ELF header. It reads the requested tag and bytes, the retained NEEDED order, associated declared symbol names, both relocation role extents and complete ordered rows, consulted symbol names, eager version halfwords and the independent GNU runtime/linked version views. These all agree as requested. The separate existing remover succeeds on both emitted files and changes one byte of the new DYNAMIC tag. It returns the original observed path absence while leaving the now-unreferenced path text in the moved pool. Dependency scrubbing remains a different operation. [Registered reader](../RegisteredReads.lean) · [Actual remover call](Remove.lean)

With the same provider supplied explicitly, the original, emitted and removed files return **22** under default execution and with `LD_BIND_NOW=1`, for both link modes. In a fresh directory where the provider is reachable *only* through the requested RUNPATH, the original fails with status 127, the emitted file returns 22, and the removed file again fails with 127. Merely changing the new DYNAMIC's JMPREL address back to the section-described table changes two file bytes. The provider then returns **11** under both launches. Path, declared symbol names and GNU versions still agree; ordered relocation rows, consulted names and eager halfwords change. This isolates actual elected-reference identity from the many simultaneous edits in a historical production comparison. [Exact read and native results](result.json)

This proves feasibility by construction and execution on two pinned originals. The fixture editor deliberately accepts exactly those source hashes. The observed outcomes do not provide a universal Lean source-usefulness theorem for a new writer, an integration into automatic policy selection, or a general glibc refinement. The next generalization is to select and transport the real GOT reference and existing PHDR coverage through source-derived placement. The registered relocation table must be followed through its dynamic pointer.

## Replay

The archive contains the two exact sources, unchanged provider libraries and the previously tested production outputs. The compiler generator and reference binaries' provenance are in the [parent experiment](../native-relocation.py). Use native AArch64 glibc, the pinned Lean 4.36.0-rc2 SDK and matching mathlib, the verified GNU sequence imports and the separate verified low interior-planner imports. The latter are used only for the low planner process. All result paths must be fresh.

```sh
mkdir "$WORLDS"
tar -xzf worlds.tar.gz -C "$WORLDS"
python3 replay.py --worlds "$WORLDS" --out "$OUT" --lake "$LAKE" --mathlib "$MATHLIB" \
  --imports "$GNU_IMPORTS" --low-imports "$PLANNER_IMPORTS" --reader ../RegisteredReads.lean \
  --prior "$GNU_SOURCES/PackageSequenceMain.lean" > replayed.json
cmp replayed.json result.json
```
