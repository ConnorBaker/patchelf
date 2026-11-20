The following is the initial isolated comparison. Its [completed f8 product/public integration](joined-f8/README.md) is separately pinned and verified.

# Independent forced-validator concision review

Comparison only, based on production `2e1ce7d0`. It does not modify the frozen public mode proof under independent review. No native build or new runtime transform.

**The extra 757 lines are not all necessary.** A checked, local reuse candidate removes 179 physical / 179 nonblank lines across the existing product theorem and its new research client. This is a source comparison, not accepted integrated retirement: the complete source-reverse/public-caller rebind is still required.

## What the actual validator reads

[validateElfFile](../../../lean/Patchelf/Elf/Validate.lean) checks actual typed `ElfFile` data in order. Its `IsValid` is not merely geometry:

| Actual predicate | Primitive information relevant to the fitting/tag edit |
| --- | --- |
| `headerCountsConsistent`, `sectionsWellFormed` | header/counts and first section's type |
| `strtabsWellFormed` | each string table's empty/first-NUL/last-NUL condition |
| `dynamicTerminated` | selected DYNAMIC length, NULL classification at every ordinal, unique final NULL |
| `dynamicStringRefsValid` | selected string-pool size, each entry's string-reference classification and index |
| `dynsymNamesInBounds` | selected pool size and symbol name indices, including zero-name exemption |
| `sectionsContentWellFormed` | content constructors, string-table termination and final DYNAMIC NULL |
| type/name uniqueness | types/names and the actual section-name string table |
| overlap, section-header separation, LOAD coverage | per-section type/offset/encoded size/flags and original header/program geometry |
| INTERP/DYNAMIC agreement | actual selected section offsets, including name-based INTERP selection |
| congruence, first uncovered section | program rows and the ordered section geometry |

This list follows [ElfFile](../../../lean/Patchelf/Elf/ElfFile.lean):294–479,511–570,628 and804. Interior pool text and non-string DYNAMIC values are ignored by these predicates, but remain relevant to the independently retained package/loader observations. Validator preservation cannot substitute for those observations.

The source pool premise must retain initial as well as final NUL, and must keep the section-name table and INTERP selector independent. A same-length replacement can otherwise change `IsValid` or the selected `.interp`. Likewise tag equality is stronger than necessary, but keeping only array size/NULL classification omits string-reference bounds. The existing `SourceSize` and `Selected` resources already state much of the needed primitive information; an additional whole validity model is unnecessary.

## Concrete reuse

The product [GrowEOF](../../../lean/Patchelf/Elf/GrowEOF.lean):1289 already contained the approximately 200-line `ElfFile.valid_mapDynamic` proof used by actual address-tag/STRSZ synchronization. New `RetagValid.valid_retag` copied that proof, weakening tag equality to exactly the validator's observations: preserve NULL classification, string-reference classification and indices of string references.

The candidate generalizes that **existing product proof once** as `ElfFile.valid_mapDynamicReads`. It retains the old theorem name and exact signature as an 11-line-cost wrapper. The retag client keeps its exact statement and becomes a direct application. No runtime definition, import, source qualifier, target validator or public mode meaning changes.

| File | Before | Candidate |
| --- | ---: | ---: |
| actual `GrowEOF.lean` | 3976 / 3656 | 3987 / 3666 |
| actual retag proof client | 224 / 218 | 34 / 29 |
| combined physical / nonblank | 4200 / 3874 | 4021 / 3695 |

The complete modified GrowEOF and the reduced retag client strictly compile with Lean 4.29.1 (`f72c35b3f637c8c6571d353742168ab66cc22c00`). This validates the theorem/API trial. The retag leaf used a copied original research import tree; it is **not** a fresh source-consistent reverse of every imported client. Neither axiom audits nor these leaf compilations establish that missing integration check. Preserve the frozen current public proof; elect this as a later source-reverse successor if desired.

## Why not promise a smaller general validator projection yet?

The five files total 757 lines: RewriteRange135, PoolSource240, RetagValid224, RetagGeometry87, RetagValidation71. The concrete change reduces that research set to567; adding the product11 gives578 rather than757. It does not remove the remaining pool-boundary arithmetic, geometry, selector transport or the source-model decoder bridge.

A reusable geometric relation could share the two copies of offset/size/type/flag transport. But a raw metadata tuple alone does not determine this validator's result: it lacks selected table contents and the NULL/reference distinctions above. A complete projection-congruence proof must also derive the existing selectors, the eight `IsValid` clauses and ordered first-failure behavior. Packaging those conclusions as assumptions would merely restate the target validation obligation. No implementation/count here establishes that larger route cheaper than the existing proofs. Exact decision preservation on arbitrary invalid sources is also stronger than the current source-valid useful-success contract.

`ModeImage.model` intentionally decodes every changed section from the actual projected byte assignments, including aliases. A proof about an imagined canonical pool/tag update must first be connected to that model. This comparison leaves the actual `CanonicalModel`/`ModeValidator`/`PreparedFile` bridge and its original-source qualification unchanged. The existing four literal public cases must be rebound after any adoption; this packet does not inherit their acceptance.

Files: `grow.patch` is the exact product theorem-only change; `RetagValid.lean` is the replacement client; `receipt.json` records counts and incomplete gates. Recommended next action: finish the frozen public useful proof, then apply this one proof reuse in its next coherent reverse. Do not start a second validator implementation or assume a new compiler is required.
