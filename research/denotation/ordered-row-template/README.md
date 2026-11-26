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
