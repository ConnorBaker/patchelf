# Stored RUNPATH qualification and normal publication at 5dfb78bf

The existing source condition proves that the pure AArch64 setter produces the requested ordered RUNPATH and retains the elected dynamic-symbol names. It admits files for which ordinary `--set-rpath` refuses. Even adding successful original `validateBytes` and retained runtime relocation records does not imply success. The native loader and the production file validator consume different observations. [Original source theorem](../README.md) · [Commands, qualification and diagnostics](cases.json)

The decisive pair changes one byte of one section header, moving an unallocated `.gnu_debuglink` start from 65007 to 65008. Both original inputs pass the setter qualification, parse, validate, retain relocations, and execute `apt --version`. The old decoded DYNAMIC ends at file offset 64992. Its physical section header still provides spare rows. Insertion consumes one spare row and increases the decoded section’s encoded size by 16. At 65007 the parsed target has one byte of section overlap. Ordinary insertion refuses and preserves the destination sentinel. At 65008 the sections meet at a boundary and insertion succeeds. The normal failure diagnostic mentions a missing `.dynstr` because dispatch tried the older named-section path after validation failed. The source-only diagnostic applies the existing section disjointness predicate to the parsed input with one extra DYNAMIC row. It predicts both results. The predicted section extent does not depend on the row’s tag, index or residual value. [Executable diagnostic](SectionCapacity.lean) · [Exact input byte changes](inputs.json)

| Original variant | Source setter qualifier | New source relocation qualifier | Ordinary set | Distinguishing observation |
| --- | --- | --- | --- | --- |
| Ordinary renamed apt with opaque read | accepts | accepts | succeeds | Kernel executes original and edited apt |
| Original `.gnu_debuglink` overlaps `.rodata` | accepts | accepts | refuses | Source and pure output both fail the validator’s section overlap test |
| Extra DYNAMIC row ends one byte inside / exactly before `.gnu_debuglink` | accepts both | accepts both | refuses / succeeds | Both original files validate and execute |
| Relocation record overlaps the rewritten row / starts in the following row | accepts both | refuses / accepts | refuses / succeeds | Both source and pure output parse and validate; the first changes a relocation record |
| Duplicate designated `.interp` name | accepts | accepts | refuses | Production byte parser rejects the source; kernel executes it |
| Incongruent, zero-length LOAD | accepts | accepts | refuses | Strict validator rejects the input; direct kernel execution here prints the apt version |

Both synthetic relocation inputs fault under direct kernel execution. They discriminate the registered record observer and command publication. The one-byte section-placement pair supplies the positive native controls. Earlier evidence for the empty LOAD invoked a loader explicitly; this receipt uses direct kernel process execution and records its own result. [Replay driver](Run.py)

## What the same executable reader now proves

The two preceding proof endpoints independently computed the path meaning and qualified retention of direct-mapped relocations for SONAME writes. The previous relocation qualifier predicted complete DYNAMIC records at the old count. A stored RUNPATH writes a tag and a value separately and appends a row. The optional new mode projects each scalar from an equal elected assignment or a licensed original-file span, then checks the predicted terminating tag. It shares the same count/format checks, elected LOAD readers, selected record extents, coordinate comparison and alignment proof with the existing qualifier. All reads in the qualification execute on the original source and planned scalar bytes. An independent equality theorem checks all old SONAME results and errors by reduction. [Projection change](SonameProjection.patch) · [Shared qualifier change](SonameRelocations.patch) · [Historical branch check](old-branch.lean.txt)

`source_records` consumes the actual existing four-proof path result and actual setter. It derives successful path insertion, the registered split path and symbol-name effect, and successful `retainRuntimeRelocations src out` for that very output. The literal witness accepts the ordinary, one-byte-boundary and shifted-record cases. It rejects the conflicting relocation from its original selected wire span. The qualifier is sufficient for direct-mapped, single nonempty DYNAMIC and supports positive stored append here. The common code also carries the prior whole-record SONAME mode. Its scalar mode conservatively registers both tag and value through the predicted terminator. [Public theorem](StoredPathRole.lean) · [Literal source witness](RoleWitness.lean)

The old path theorem imported 37 modules / 9,734 physical lines. The new path-plus-relocation theorem imports 47 / 10,763. The union of the two preceding independent cones was 46 / 10,708, so joining their actual properties adds 55 physical lines beyond that union. The witness imports 48 / 10,818. The historical comparison leaf and SDK are outside those cones. Four research modules were rebuilt for the new witness, with all 44 unchanged transitive source/artifact pins verified on the established four-root 5dfb78bf parent. The same public old path source has no dependency on either changed module. No production leaves changed. [Build and axiom receipt](verification.json) · [New compiler graph](cone-new.json.gz) · [Old graph](cone-baseline.json.gz)

A normal-command theorem over a smaller source family must still connect `Parser.parse` on the emitted bytes to the source parsed ELF with an additional DYNAMIC row. In particular, `sectionsNonOverlapping`, `shdrSectionDisjoint` and `sectionFileInSomePtLoad` use decoded encoded sizes. Freezing every physical section header does not preserve those predicates by itself. The source-only extent diagnostic above is an executable falsification and prediction; the universal parsed-output correspondence remains open. The native dispatcher additionally uses `parse input`, target validity, the source cache election for a changed output, and the appropriate machine-specific publication branches. [Production validator](../../../../../../../../lean/Patchelf/Elf/Validate.lean)

## Replay

Use the Lean 4.29.1 production library at 5dfb78bf and the same established [four-root source and library](../../../../../../foreign-soname/fresh-allocation-closure/reader-sharing/joined-5df/receipt.json). Rebuild the 19-module original source witness using the [earlier script and patch](../final-5dfb/README.md). Then run the following commands with distinct fresh output directories. The fixture generator checks both parent ELF hashes and every generated byte mutation.

```sh
python3 rebuild.py --donor "$FOUR_ROOT_SOURCES" --imports "$FOUR_ROOT_LIBRARY" \
  --lib "$PRODUCTION_LIBRARY" --lean "$LEAN" --out "$ROLE_BUILD"
python3 fixtures.py --renamed "$RENAMED_APT" --opaque "$OPAQUE_APT" --out "$INPUTS"
python3 Run.py --out "$CASES" --cli "$PATCHELF" --proof "$ORIGINAL_PROOF_LIBRARY" \
  --lib "$PRODUCTION_LIBRARY" --lean "$LEAN" --seeds "$INPUTS" \
  --layout "$INPUTS/overlap" --original "$INPUTS/baseline" --gates "$PWD/FlagGates.lean" \
  --roleimports "$FOUR_ROOT_LIBRARY" --rolestage "$ROLE_BUILD"
```

Root independently repeated the offset intervention on the distinct header-ident alias (unmodified file SHA-256 `542314488f43901342c49281f2381297cf829ed63296c0653f24141811100423`). At offsets 64992, 65007, 65008 and 65009, all four original apt files executed and the original stored source theorem admitted `libc.so.6`. Ordinary commands for the first two preserved the output sentinel and returned 1; the last two succeeded. The public refusal on this source reported missing .dynstr after dispatch fell through. That diagnostic alone does not identify the earlier validator stage.
