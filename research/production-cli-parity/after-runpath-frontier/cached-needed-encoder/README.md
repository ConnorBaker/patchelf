# Re-encoding the source-projected ELF after cache deletion

The existing production encoder realizes a complete parsed `ElfFile` on a decidable source domain. The `realize_useful` theorem consumes validity and `EncodePreconditions` of the independently computed source projection, produces the actual encoded bytes and gives equality of the fresh parse with that projection. All checks inspect source-derived rows. The elected note and source parse in the runnable caller come from the supplied file. Production code remains unchanged. [Source projection](../cached-needed-dispatch/SourceCacheModel.lean), [reflection and theorem](EncodeCache.lean), [original encoder law](../../../../lean/Patchelf/Elf/ByteRoundtrip.lean#L2022)

The preconditions check synchronized DT_STRSZ, pairwise disjoint encoder extents, ELF identification bytes, word bounds of the header and all rows, and empty NULL section payloads. Finite section and program checks supply the proof fields. The encoder checks the declared model. Outside the theorem, the experiment invokes the original replacement request on its output, restores the source's file trailer, compares all elected owner/auxiliary observations and validates the eventual bytes. [Actual caller](Encoded.lean), [encoder](../../../../lean/Patchelf/Elf/Encoder.lean#L828)

| Source or perturbation | Observed result |
| --- | --- |
| Registered cached executable and two linker-spaced GNU strip variants | Original and final provider worlds exit 0. Cache-note extent is zeroed. Removing a 64-byte section header shortens the candidate by 64 bytes; production sparse removal preserves file size. |
| Registered cache with 21-byte trailing application data | The production trailer procedure restores one nonzero gap and all 21 trailing bytes. The net output is still 64 bytes shorter. |
| Declared note overlaps ELF identification or the live dependency name | Re-encoding admits both. Both validate and retain the requested owners and GNU version requirements. The original declared note extent contains nonzero bytes in both outputs. |
| Entry instruction in executable PT_LOAD outside every section | Source and production sparse replacement exit 0. Encoded replacement passes the round-trip and validator, preserves the elected names and scrubs the note, then dies with SIGILL. Source and sparse writer retain bytes 70 04 00 14 at file offset 0x300. Re-encoding sets them to zero. The loader uses the unchanged e_entry of 0x300. |
| Linked extended static symbol section index | A source STT_SECTION symbol uses SHN_XINDEX and raw extended ordinal 26. After deleting preceding section 24 the candidate retains 26, changing the selected section from .strtab to .shstrtab. Native execution still exits 0. The production cache path rejects the unsupported index transport and preserves the output sentinel. This constructed source lies outside the earlier no-GROUP/no-SHNDX profile. |

The entry test is inside the earlier cache source-room profile. Two input files with the *same complete parsed ElfFile* give exit 0 and SIGILL solely by varying those four mapped bytes. Neither reconstructing all model fields nor using the existing trailer procedure recovers that information. The encoder begins with a zero-filled buffer; the trailer procedure treats program-covered positions as owned. A shared encoder would need source-byte preservation for the actual mapped-byte contract plus explicit destructive authority for the retired note. Links and section ordinals in opaque payloads remain additional observers. [Reproducer](replay.py), [observations and hashes](receipt.json), [trailer policy](../../../../lean/Patchelf/Elf/FileTrailer.lean)

The reflected construction adds 79 Lean lines to the 38-line source projection; the comparison CLI adds 40. Recursive compiler-reported repository-source import counts are 74 modules / 23,446 physical lines for the projection, 78 / 26,454 for the certifying constructor, and 79 / 26,494 for the CLI. These totals count the production `Flags` import of the existing projection, exclude SDK/dependency sources and include erased proofs. No lines are retired. On pinned Lean 4.29.1, `#print axioms` on the original theorem and new caller reports `propext`, `Classical.choice`, `Quot.sound` and three inherited native bitvector axioms for UInt16/32/64 read-after-write. The previously published cache-stage proof has the first three only. [Scalar round trips](../../../../lean/Patchelf/Elf/ByteLevel.lean#L284), [stage comparison](../cached-needed-dispatch/README.md)

## Replay

Prepare the sibling cache controls and their native `fixture` and `cases` directories on an AArch64 GNU/Linux host. Supply `LEAN` and `LEAN_PATH` as in the sibling build. The writer is the raw-operand production revision 1fc1742 or the source-identical ed73436.

```sh
./build.sh "$work/encode-imports"
python3 replay.py --fixture "$work/fixture" --cached-cases "$work/cases" \
  --writer "$writer" --lean "$LEAN" --imports "$work/encode-imports" \
  --output "$work/encode-cases"
```

The replay compares file contents and actual subprocess outcomes. It deliberately executes the bad-entry controls in subprocesses with core dumps disabled.
