# What each fitted-mode consumer reads

The ordinary 2e1ce7d0 command converted the split DYNAMIC source from RUNPATH to RPATH. Under the alternate provider environment, the two native functions changed from 71/99 to the requested 35/99. This also worked on an original with the HASH and GNU_HASH rows exchanged in the mapped DYNAMIC alone. Each table kept its own nonpath order through the edit.

| Comparison against the respective original | Ordered nonpath rows | Four selector rows | Numeric policies | Version demands | Relocated imports | Actual public check |
|---|---|---|---|---|---|---|
| Ordinary result on either original | equal | equal | equal | equal | equal | succeeds |
| Original RUNPATH tag restored in just one table, either origin | equal | equal | equal | equal | equal | requested path differs |
| VERNEEDNUM set to zero in either table | changed | equal | changed | equal | equal | dynamic policy differs |
| HASH and GNU_HASH exchanged in just the mapped target | changed | equal | changed | equal | equal | dynamic policy differs |
| VERSYM halfword for ordinal 2 changed from 3 to 2 | equal | equal | equal | equal | changed | relocated import binding differs |
| Two JMPREL records exchanged | equal | equal | equal | equal | changed | runtime relocations differ |

The last two interventions keep the emitted DYNAMIC rows byte-identical to the successful result. The edited VERSYM selects the other version of `api`: the reopened file returns **88/99** under the same environment that returns **35/99** for the genuine command result. The stronger whole-array equality *between original and output* already fails on both genuine results, because the requested mode changes a tag.

In the actual product, `PathVersionNeeds.sectionsWith` follows the VERNEED section count and linked pool, while `MappedRequirements.demandRows` follows the unique per-mapping VERNEED pointer and the chain. The four tested selectors are SYMTAB, VERSYM, VERDEF and VERNEED. `roleImports` additionally reads the used symbol row, its halfword, the matched requirement and any colliding local index. `collect` preserves relocation use order and duplicates despite caching by ordinal. The two uses here are AArch64 JMP_SLOT ordinals 1 and 2. `MappedPathSet.policies` separately preserves the original ordering of its projected rows. A proof can therefore transport unchanged field selections through the mode edit while still accounting for the actual bytes at each selection.

`ReadRoles.lean` calls the original product declarations. The two successful outputs came from the pinned native command, and the remaining targets are explicitly labeled counterfactual byte changes. The Python replay imports no ELF reader. Supply the product, split store source, both provider directories, Lean 4.29.1 and the checked product import directory. The replay checks the two initial hashes and compares all outputs with `expected.json`.
