# Deriving operand positions from the row sequence

At `4ba1facb5`, ADD NEEDED and SET SONAME compute the rows preceding DT_NULL and the addresses for the selected names. We tried replacing these two calculations with an ordered list of retained rows or desired names. Numbering the whole list before projecting to names supplies their operand addresses. Interpreting that list with the assigned names supplies the bytes. The proof must still show the projection contains exactly the requested names and preserves every unselected row in order, including when the two lists differ in length. [Selected constructor](../../../theory/ElfTheory/Addition.lean) · [Comparison patch](candidate.patch.gz)

| Addition module including proofs | Physical lines | Bytes |
|---|---:|---:|
| Selected | 352 | 20,212 |
| Single ordered sequence | 357 | 20,746 |
| Second indexing formulation | 355 | 20,752 |

The first comparison also added two lines to the independent source probe. The isolated native executable had SHA-256 `91c949ec1c9dc90bdd08eecf19e75e6d574dcbcd577b9f33bfdf6701b4aaf91c`. Five successful outputs were byte-identical, including a SONAME requiring index 298 and a shifted dependency requiring index 500. The positive and negative original-file controls and cache replacement tests passed. Each of the 74 distinct upstream scripts gave the same outcome (75 entries, 9 passes, 57 failures, 9 skips). Both implementations refused the six initial SET/ADD, equal-spelling conversion and append cases accepted by pinned upstream. The 5,196-line product remains selected at this revision. [Native name and operand observations](../../../theory/tests/soname_choice.py) · [Cache and retained-pointer observations](../../../theory/tests/needed_cache.py) · [Script results](../../../theory/tests/upstream-suite.json)

Apply the archived patch in a disposable checkout at `4ba1facb5`. It uses the production module name for the test import. Build using the pinned toolchain.

```sh
gzip -dc /path/to/candidate.patch.gz | git apply -
cd theory
lake build
python3 -B tests/soname_choice.py --require-success --require-add
python3 -B tests/needed_cache.py --require-success --check-source
```

## First RUNPATH and original operand choice

For any tag, original rows and new indices, assigning the original occurrences followed by the new ones reduces to appending the new pairs. Induction over the original rows proves the equality, including interleaved occurrences and an empty list of new indices. The EOF writer already computes that append. Running the ordinary occurrence traversal on its EOF specialization added eight lines and reread the old occurrences. Both implementations use the same format-aware stopped row encoder. One projection law now covers every nonzero tag through the pool rebind, including the two changed metadata tags and all ordered NEEDED and RUNPATH values. The source still has to supply one complete additional row and the operand under the next stop. [Checked equality of serialized bytes](Occurrences.fragment.lean) · [Row equation and source certificate](../../../theory/ElfTheory/FirstPathSource.lean) · [Ordinary occurrence assignment](../../../theory/ElfTheory/Addition.lean)

On the original big-endian MIPS file the new path index is 133, represented by bytes 00 00 00 85 starting at offset 652. The width-only operand selector at `ebd722587` refused to retain byte 652 and permitted retaining byte 655. On little-endian MIPSel the two decisions reverse. The selector now reads the original scalar in the file's byte order, encodes the proposed scalar in that same format, and checks the actual bytes read by retained consumers. All eight single-byte cases agree with the EOF writer, with six admissions. All four ELF formats also retain the preferred index 257 when index 1 spells the same name. The bounded comparison against the old scalar permission covers 11,200 little-endian cases, including 10,085 refusals, and found 26 changed big-endian results in the same grid. The general ADD command still requires its original ELF64 little-endian admission. The exact optional-index comparison between byte-level spelling requirements and slice matching covers every ELF format at the new operand checker. Its width-only formulation remains at revision `3191d92a9`. [All-input spelling-choice comparison](../../compact-editor/bounded-spelling-roots/ResidentChoice.lean) [Scalar and file controls](Formats.lean) · [Format admission](../../../theory/ElfTheory/Removal.lean)

Across the 16 upstream originals, four bare SETs and twenty explicit single-byte subscriber cases emitted byte-identical results on the two revisions. The other 72 requests refused on both. The executable and proof changes remove three lines from Addition and twelve from FirstPathSource. The unchanged EOF resource theorem still derives a fresh interpretation of the grown file. Ordinary ADD's equal-size input does not supply that implication. [Byte comparison](Publication.lean) · [Source-to-file theorem](../../../theory/ElfTheory/FirstPathPublication.lean)

With the pinned Lean toolchain, run the format controls once from `theory/`. For the raw byte comparison, run the same `Publication.lean` from each built revision's `theory/` directory using the absolute path to this script, the same upstream fixtures, and separate empty output directories. Compare stdout and the directories using `diff -r`.

```sh
lake env lean --run ../research/denotation/ordered-row-template/Formats.lean ../tests/no-rpath-prebuild
lake env lean --run "$PUBLICATION" "$FIXTURES" "$OUTPUTS"
{ echo 'import ElfTheory.FirstPathSource'; cat ElfTheory/Addition.lean ../research/denotation/ordered-row-template/Occurrences.fragment.lean; } | lake env lean --stdin
```

## Can one standard traversal retire the row writers?

At `39c32eaf3`, the selected public SET and ADD use `Selection.replace`. On NEEDED it prepends the sorted, deduplicated requests ahead of the original occurrences. On SONAME and path it preserves every old occurrence except the last and supplies the requested sequence there. A mode conversion first retags the opposite path, preserving occurrence order. The row constructor assigns indices to those elected slots and appends surplus at the old stop. REMOVE needs a vote across the participating bounded string tables and can refuse. First insertion also rebinds the pool address and width. The common format-aware DYNAMIC encoder is already shared. [Public routes](../../../theory/ReplacementCmd.lean#L110) · [Occurrences and modes](../../../theory/ElfTheory/Addition.lean#L47) · [Multi-table vote](../../../theory/ElfTheory/RemovalNames.lean#L17) · [First insertion](../../../theory/ElfTheory/FirstPathSource.lean#L10)

I substituted Lean's `List.filterMapM` in the complete Addition module. In REMOVE the effect is `Option` and a row can be accepted, skipped, or lack a common answer. In ADD and SET the effect is `StateM (List Nat)`. A selected slot consumes the next index if present, otherwise disappears. The indices left after the traversal supply the new suffix. A kernel-checked equality covers every tag, index list, and row order, including duplicates and shorter replacement lists. The existing extraction and unselected-order proof was kept at the same statement. Its proof now has to expose the result and residual state of the cons traversal. This change reuses the same library combinator as REMOVE and retires no public writer. [Production diff and all-input equality](state-traversal.patch) · [Existing removal traversal](../../../theory/ElfTheory/DynamicRows.lean#L69) · [Lean implementation](https://github.com/leanprover/lean4/blob/v4.36.0-rc2/src/Init/Data/List/Control.lean#L209) · [Lean cons law](https://github.com/leanprover/lean4/blob/v4.36.0-rc2/src/Init/Data/List/Monadic.lean#L121)

| Source including ordinary proofs | Original lines / bytes | State traversal lines / bytes |
| --- | ---: | ---: |
| Addition | 731 / 44,489 | 745 / 45,333 |
| Ordinary command closure, 51 files | 7,067 / 374,486 | 7,081 / 375,330 |
| Maintained closure, 58 files | 7,790 / 415,152 | 7,804 / 415,996 |

Only that module changes. The whole counts use the same import manifests and the measured module delta. The comparison-only all-input proof and research controls are outside both closures. No trial native or separate suite score is claimed. Even deleting all 16 physical lines from the existing `occupants` and `projections` block without replacement would give 7,774 maintained lines. The earlier ordered-template and EOF specialization comparisons above also retain the writer. [Measurement method](../../measure-theory.py) · [Existing single-cut frame and source theorem](../../../editor/Editor/DynamicPrefixProof.lean#L145)

Mathlib's `List.replaceIf` exactly preserves input length for every mask and every replacement list. This fails the ADD and REMOVE occurrence-count equations. Lean's `filterMap_filterMap` composes two partial readers by `Option.bind`. An individual pure `filterMap` can only reduce or preserve length. Neither law supplies fresh occurrences, their physical roots, or permission to write them. A stateful traversal with a final suffix can express the operation, at the measured cost above. [Mathlib definition](https://github.com/leanprover-community/mathlib4/blob/25af27fb7047bced697eba2c9c7932584be12c21/Mathlib/Data/List/Defs.lean#L414) · [Lean filter-map bound and fusion](https://github.com/leanprover/lean4/blob/v4.36.0-rc2/src/Init/Data/List/Lemmas.lean#L1457) · [Checked width law](OccurrenceReads.lean)

Two original encoded DYNAMIC tables agree on the ordered operand list for **every** tag. Both carry NEEDED indices 2 and 3, pointing to `ab` and `b` through all three pools. Removing both dependencies gives identical live sequences. In the first original the third physical row carried 3; in the second it carried 7. The selected `DynamicRows.select?` therefore emits stop operands 3 and 7. Both original scans and both resulting rows are kernel-checked. This distinguishes retaining the actual stopped word from promising only the remaining live occurrences. The existing package test has a program that reads such an operand. A per-tag model suffices for the ordered name question but cannot recover this byte promise. The admitted byte-level constructor and its original resource theorem carry this additional reading. [Exact two-table control](OccurrenceReads.lean) · [Running address consumer](../../../theory/tests/remove_needed.py#L185) · [Selected stop and source law](../../../theory/ElfTheory/DynamicRows.lean#L87) · [Qualified public removal](../../../theory/ElfTheory/Removal.lean#L249)

To replay, apply the patch to `git show 39c32eaf3:theory/ElfTheory/Addition.lean` in a temporary mirror of that relative path and compile the resulting file against the selected theory and editor oleans with Lean 4.36.0-rc2. The last comparison-only block proves equality to the original recursion. Compile `OccurrenceReads.lean` with the same Lean and include the existing mathlib `25af27fb70` oleans and its dependency oleans in `LEAN_PATH`.
