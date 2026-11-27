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
