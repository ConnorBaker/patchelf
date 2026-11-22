# One object reader for stored bytes and source forecasts

A registered package dependency edit promises to preserve the declared bytes and the per-page Linux and glibc mapped values of selected (symbol table, row) occurrences. Cache removal can shift a table's ordinal. The original-file theorem predicts which surviving symbol records the edit will read, then proves that the ordinary reader of the emitted bytes produces the promised observations. The joined design used to implement the choice of records twice. [Original file contract](../selective-roster/README.md) · [Original source obligations](../source-proof/README.md)

The executable now takes the file length and a function from a record schema, record origin and field to a decoded scalar. Ordinary clients supply the actual length and byte decoder. The erasure proof supplies the original extent and the scalar implied by its checked sparse assignments. Both use the same section enumeration, table geometry tests, row ordinals, allocated-owner checks, reserved-index diagnostics and NOTE exception. The final object interpreter also shares the ordered subscription lookup, declared file bounds, selection of active page worlds and runtime origin lookup. Subjects in different activation roles remain distinguishable even when they read identical bytes. [Product changes](product.patch) · [Proof consumers](proof.patch)

Two old projection names remain as Lean abbreviations. The byte readers retain their interfaces. Six universally quantified equalities hold by reflexivity between literal parent definitions and the new definitions. This covers all failure values and their order, repeated IDs, initial accumulators, skip predicates, lengths and fields. The separate acquisition theorem continues to cover the older full-roster reader's successful results. The six equalities test this refactor on the already selective reader. The source proof still requires a valid selected erasure, licensed writes and congruence of the relevant section and symbol records. The application still reads its original, staged and published files separately. [Six literal comparisons](compare.py) · [Earlier acquisition comparison](../selective-roster/Acquisition.lean)

## Matched costs

Each entry gives modules / physical Lean lines / distinct project import edges on Lean 4.29.1. The union includes the executable and the stated proof clients. The proof-only alternative shares the previously available row congruence and drops a 68-line proof. The combined column also shares the two executable readers and uses Lean's `List.mapM_map` and `List.map_congr_left` in the cache-note proof, accounting for three of its lines saved. [Parent](../selective-roster/cost.json) · [Proof-only variant](../erased-objects/shared-roster/receipt.json) · [Combined graph](cost.json)

| Roots | Selective parent | Proof-only sharing | Combined |
|---|---|---|---|
| Main | 147 / 34,891 / 345 | 147 / 34,891 / 345 | 147 / 34,905 / 345 |
| Main and intermediate-coordinate qualifier | 197 / 37,995 / 433 | 197 / 38,040 / 433 | 197 / 38,012 / 433 |
| Main and original-file publication | 200 / 38,265 / 440 | 199 / 38,199 / 439 | 199 / 38,157 / 439 |
| Same with prior acquisition theorem | 203 / 38,418 / 444 | 202 / 38,352 / 443 | 202 / 38,310 / 443 |

The strong publication union saves 108 lines against the parent, including 66 from proof-only sharing. At the weaker intermediate endpoint it costs 17 lines more than the parent. The executable adds 14 lines in two modules. If the six additional literal migration equations and their copied definitions are retained, charge 113 more lines and one import, giving **203 / 38,423 / 444** with both comparisons. This is five lines above the parent's union with the acquisition theorem alone. The measurements give no runtime speed comparison. [Compiler-resolved graph delta](bindings-delta.json.gz) · [Declaration audit](audit.log)

## Publication controls

The original-file qualifier and actual registered file action agreed on four cache/symbol-table orderings, including the reversed owner case. When a separate object lay above the supported address limit, registering only row 50 still succeeded on both early and late cache arrangements. Registering that high object or the erased owner preserved its prior refusal. A cacheless original retained its distinct qualification error. All successful byte hashes and all three failure messages matched the selective parent. The 22 ordinary file actions separately checked enrollments, absent occurrences, owner erasure and byte-identical replacements. [Nine original-file results](public-cases.log) · [22 file controls](../controls.py) · [Expected file verdicts](../controls.log)

## Replay

Supply the flat selective and state-carrying product and original-file proof from the parent. The driver verifies every parent source and compiler facet, applies the two patches, recompiles the complete affected reverse closure and checks final import bindings, kernels, axioms and actual file actions. The parent exposes its materializer as `run(sdk, transport_product, public, inputs, work)`, with outputs in `work/lib` and `work/upper`. [Parent replay](../selective-roster/replay.py) · [Transport product reconstruction](../replay.py) · [Combined replay](replay.py)

```sh
python3 -B replay.py "$SDK_BIN" "$JOINED_PRODUCT" "$JOINED_PROOF"
```
