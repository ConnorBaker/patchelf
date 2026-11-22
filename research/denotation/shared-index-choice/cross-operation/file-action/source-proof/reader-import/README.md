# A read-only DYNAMIC congruence for the registered dependency file action

The checked file-action proof needs to know that two bounded DYNAMIC scans agree when their individual entry decodes agree. Importing the proof that the entire encoder round-trips forced 2,062 extra source lines into this caller. The experiment moves the two public congruence declarations to a 44-line module importing only Schemas. ByteRoundtrip re-exports them and still uses them in its original proof. The executable decoder, encoder, Main and registered file action retain their original definitions. The proof follows the executable decoder's generated induction principle at its bound, its first DT_NULL and its recursive branch. This covers arbitrary offsets, counts and initial accumulators.

DecodedFrame also needs Parser for section-content decoding, so its two imports now name both dependencies explicitly. Removing ByteRoundtrip also removes its two splice tactic modules from the file action. The counts below use distinct modules, physical source lines and project import edges from the complete compiler-bound graph.

| Compiled roots | Original | Read-only interface |
|---|---:|---:|
| Main alone | 147 / 34,863 / 345 | 147 / 34,863 / 345 |
| Main + SourceFile with projected operands | 177 / 38,452 / 397 | 175 / 36,390 / 392 |
| Main + SourceFile with original word operands | 178 / 38,551 / 398 | 176 / 36,489 / 393 |
| ByteRoundtrip alone | 25 / 14,427 / 65 | 26 / 14,428 / 67 |
| Main + projected SourceFile + ByteRoundtrip | 177 / 38,452 / 397 | 178 / 38,454 / 400 |
| Main + word-operand SourceFile + ByteRoundtrip | 178 / 38,551 / 398 | 179 / 38,553 / 401 |

Edges count each importer/importee pair once. The parent receipts mixed distinct product edges with compiler occurrences for research imports. In the final command closure AssignedSlice emits StoredNeeded three times and ExactFramed emits NeededReplacement twice. Main has 345 distinct edges (347 occurrences), the final command and word proof have 393 (396 occurrences), and adding ByteRoundtrip gives 401 (404 occurrences). The original receipts remain frozen.

The two-consumer union grows by two lines. The reduction is in the dependencies of the file-action proof. DynamicReadCongr uses the pinned Lean core with no Mathlib dependency. The old encoder proof and its top theorem parse_encode_roundtrip pass a fresh kernel check. An additional attempt to build the historical umbrella from 879f38674 encounters an error in its untouched Adapter.lean at line 94 (a proof of `n < ds.size` supplied where `n = 0 ∨ n < ds.size` is expected). Adapter has no dependency on the changed proof modules. The kernel result here covers ByteRoundtrip and the two file-action profiles.

SourceFile.lean is identical across all four profiles (SHA256 `c16b47dd4fdd29be57f7656b54b446a95192830b4f6664303c72dbcc859b0812`). The additional 99 lines for the word-operand profile prove changed NEEDED values from complete original tag/value lanes and exact 8-byte assignments. Splitting one accepted assignment into two adjacent 4-byte writes preserves the complete output. The projected qualifier accepts that schedule, while the word qualifier reports `DYNAMIC operand`. This distinguishes an original resource condition for the actual writer from a characterization of arbitrary equivalent assignments. [Original operand proof and discriminator](../../validation/word-operands/README.md)

Both profiles reproduce all five ordinary commands from the parent receipt. The genuine watched source and the 469-byte named table publish 70,912 bytes with the two distinct parent output hashes. At 456 bytes the failure is `new index exceeds named dynstr`. At 457 bytes and on the strict source the failure is `original readers offer no common licensed index`. In the prepared-fixture run every original hash remains fixed and all three refusals preserve an existing destination sentinel. [Command records](../cases.json)

## Replay

Run with the pinned 4.29.1 SDK bin directory and a compiled normal product bound by the 879f38674 file-action ledger. The script verifies all normal source and facet hashes, creates independent temporary files, reconstructs both proof profiles, rechecks compiler imports and hashes for rebuilt modules, and runs the kernels, actual commands and split-write discriminator. Optional `--public DIR` reuses authenticated unaffected proof modules from the parent. Optional `--fixtures DIR` reuses the five hashed original files and checks sentinel preservation. Otherwise the parent fixture generator prepares the five inputs.

```sh
python3 replay.py /path/to/lean-4.29.1/bin --product /path/to/bound-879f38674
```

The parent proof receipt is 996fcfe4b. The original-operand proof is d4cdd573605b66fd4e962d9c8c1a7cf8f1370dc1. The two JSON files record source, compiled facets and direct-edge changes relative to the full parent ledger, plus transitive counts for each root. The replay recompiles SourceFile even when its module bytes happen to match. Its parents are rebound before compilation. [Parent bindings](../bindings.json.gz)
