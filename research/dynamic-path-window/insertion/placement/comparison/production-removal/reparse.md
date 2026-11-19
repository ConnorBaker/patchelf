# The changed-byte removal step and its own output header

The production removal proof now follows the intermediate array into `flagStep`. On a freshly initialized caller state, when the source's named dynamic string pool is disjoint from every independent program payload, the **entire** post-write step reduces to one production `parse` for changed bytes. It returns the actual parsed target and the emitted bytes on success and propagates the parser's own error on failure. The unchanged-input case returns the initial state. This is an equality for all intermediate arrays. No assumption says that the target parse or validation succeeds. [Complete post-write equality](Restore.lean) · [Actual caller and write step](../../../../../../lean/Patchelf/CLI.lean) · [Flag state and file publication](../../../../../../lean/Patchelf/CLI/Flags.lean)

The proof derives this equation from the source interval condition by following `pathProgramReads`: its loop elects no reads, so `restorePathProgramReadsIn` returns its argument for any parsed target. An ordinary ELF file can contain overlapping payload readers; the theorem qualifies the zero-reader case. An on-disk resolution cache and old-section history have separate effects. The legacy ELF64LE solitary removal route takes this state from the real file/body split, so the joined theorem requires the body and parsed state to agree. [Interval election and restoration](../../../../../../lean/Patchelf/Elf/PathProgramReads.lean) · [Source profile and actual IO action](Restore.lean) · [Existing removal dispatch](dispatch.md)

## What is derived about the target parse

For the source profile already used by `removal_to_step`, add the numerical condition that the changed 16-byte slot misses the source ELF header, program table and section table. Source parsing itself implies that the table extents fit. The joined `removal_to_reparse` then produces the actual intermediate bytes and establishes:

* Running the target’s own `Parse.parseHeader` succeeds. The complete decoded program and section header arrays agree with the source.
* Reading the target’s first PT_DYNAMIC from that target header and decoding its own active rows returns the retained source prefix followed by `DT_NULL(0)`.
* The actual section-type selector still elects the same index. When the two declared capacities agree, decoding the selected section also returns those rows.
* On the source profile for program reads, running the original flag dispatcher on its original state equals the actual remaining target parse and state construction described above.

The generic interval lemmas reuse production's existing schema slice laws and `firstIdxWhereIn_congr`. They replay both success and errors of the fixed-length header parser and transport the LOAD congruence check in both directions. A growing or relocated header/table needs a different proof. An insertion that takes `ClassView.setClassPath` has a separate public route. [Source-to-output theorem](Selected.lean) · [Read-frame lemmas and header bounds](Reparse.lean) · [Existing schema laws](../../../../../../lean/Patchelf/Elf/Schemas.lean) · [Production section selector](../../../../../../lean/Patchelf/Elf/SectionOps.lean)

The public generic result still leaves the target’s eight-clause `ElfFile.IsValid` decision on section contents outstanding. The path operation's fixed row count change can shorten the parsed DYNAMIC section's encoded size while leaving its declared wire size fixed. A complete refinement must bind the other section-content readers, source-to-target name and pool lookup, collisions allowed by the admitted layout, trailer retention and final loadability. These proofs also distinguish the stronger final validator from source parsing. [Production parse and validation](../../../../../../lean/Patchelf/Elf/Parser.lean) · [Final validation](../../../../../../lean/Patchelf/Elf/Validate.lean) · [Trailer ownership and restoration](../../../../../../lean/Patchelf/Elf/FileTrailer.lean)

## Installed successes and a final rejection

The replay starts from installed AArch64 `true` and `ls`, asks the frozen production executable to add RPATH `$ORIGIN/lib-reparse`, and traces the actual production remover. Both have an unchanged split body, absent cache, disjoint header/table ranges, and no independent program payload intersecting the named pool. The complete target parse passes, the full flag action agrees with the intermediate array, trailer restoration is identity, final validation passes, and the published executables retain their native `--version` output. [Exact source, intermediate observations, published bytes and commands](reparse-installed.json) · [Production stage observer](ObservePublication.lean) · [Replay](replay-reparse.py)

One source mutation changes the second LOAD's declared alignment on the `true` input from 65,536 to 131,072 at byte 280. It preserves the selected path slot, both DYNAMIC origins and capacities, and every arithmetic separation above. The changed source still passes the production parser. Its compacted result passes the complete target parser, `flagStep` and trailer restoration. The final production file command refuses it because `p_offset` and `p_vaddr` are incongruent modulo the declared alignment. The requested output stays absent. This separates a necessary source property for this frozen-PHT validation route from the path equation. Execution of the altered binary was not part of the control. [Source mutation and exact refusal](reparse-installed.json) · [Congruence transport](Selected.lean)

## Verification and cost

```sh
./verify-reparse.sh "$SDK_429" "$BUILT_PRODUCTION_LEAN_PROJECT"
python3 replay-reparse.py --patchelf "$PRODUCTION_PATCHELF" --sdk "$SDK_429" \
  --project "$BUILT_PRODUCTION_LEAN_PROJECT" /usr/bin/true /usr/bin/ls
```

The proof used the source-consistent 3b5f6f9 production closure with Lean 4.29.1. The verification script rebuilds the three earlier research modules and all new modules, treats warnings as errors, and checks every owned declaration against the standard axiom set. It prints import and source identities. [Kernel record](reparse-kernel.txt) · [Verification script](verify-reparse.sh) · [Declaration audit](ReparseAudit.lean)

The new proof modules total 290 physical lines, including audits: 92 for generic bounds and table replay, 78 for source reads and the post-write action, and 120 for selection and the joined public result. The native stage observer adds 40 lines and exhaustive audit script adds 18. No production implementation was retired. The 120-line join repeats source qualifications from the previous public theorem. These are proof costs, and they favor moving the retained-observation interface closer to the semantic operation before extending another independent clause-by-clause proof.
