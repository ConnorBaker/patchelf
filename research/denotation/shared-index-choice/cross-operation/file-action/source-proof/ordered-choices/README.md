## How the original offers determine the dependency edit

On the GNU package, enrolling only symbol 47 preserves a byte in the path field. Both NEEDED codes 224 and 456 then spell the requested dependency names and satisfy the enrolled reader. The ordinary file action picks 224. The previous source proof refused both guesses because its qualifier required all feasible codes to encode the same integer. Enrolling symbol 50 adds a read of the low byte of the dependency field. Only 456 then qualifies. The revised proof computes the assignment directly from the original file, the replacement pairs and the subscription. [Previous qualifier](../SourceFile.lean) · [Original and emitted file hashes](cases.json)

`Feasible` requires each original field to decode. An unchanged field retains its bytes. For a changed field, any index in the bounded original range suffices if both original string lookup results match the request and the individual write preserves its reads. `assign_of_feasible` proves, for every list of sites, that these conditions imply success of the **actual** `StoredNeeded.assign`. The witness offered by the proof can differ from the chosen index. For every changed field in its result, `chosen_field` identifies the encoded value as the least feasible index. Its proof reuses Lean's `List.find?_range_eq_some`. The file entry calls this same assignment through `sourceAssignments`, whose error result carries a proof that at least one site lacks its required original resources. This adds no second candidate search. [All-site sufficiency and least representation](OrderedOffers.lean) · [Exact integration patch](source.patch)

The normal caller derives its original dependency observations from the already decoded sites and the original read acquisition. It uses the first physically changed field to supply the old and new integer to the separate wire proof. The registered caller no longer needs to guess 200 and 224 or 456. Its `Effect` still proves fresh dependency and object readings, validation, and the actual file action after reading the original. The whole-schedule license, wire constraints, cache absence, populated-hole condition and IO boundary stay in force. The original operand proof checks every live DYNAMIC row against that substitution. Applicability beyond this single-substitution profile would need another wire proof. [File action and domain](../README.md) · [Word-lane qualifier](../../validation/word-operands/README.md)

| Original and enrolled occurrences | Source-feasible indices for the changed site | Actual published code |
| --- | --- | --- |
| GNU watch, 47 | 224, 456 | 224 |
| GNU watch, 50 | 456 | 456 |
| GNU watch, 47 and 50 | 456 | 456 |
| Strict source, 47 | 224 | 224 |
| Strict source, 50 | empty | refusal |
| Separate named table size 456, 50 | 456 | refusal at the named-table bound |
| Separate named table size 457, 50 | 456 | 456 |

The last two files differ by one byte in the named .dynstr size. Their original observations satisfy the all-site assignment theorem on both inputs. At size 456 the proposed index falls outside the separate named table. At 457 the actual file action succeeds, including fresh enrolled values. The 14 matched file actions also exercise repeated and reversed subscriptions, a missing occurrence, and three original overlapping-table variants. The source fixture driver constructs the all-site premise by independently enumerating the bounded original offers and invokes the theorem. The file driver invokes the public constructor without integer witnesses, runs the normal file action and compares the entire destination to both the certificate and the expected literal write. A refusal must preserve the destination sentinel. [Independent original witnesses](OffersCase.lean) · [Real file action](OrderedCase.lean) · [Results](cases.json)

| Main and source proof | Modules | Physical Lean lines | Distinct imports |
| --- | ---: | ---: | ---: |
| Earlier uniform-encoding proof before the reader split | 177 | 38,452 | 397 |
| Original operand proof and read-only DYNAMIC congruence, uniform encoding | 176 | 36,489 | 393 |
| Same reader and operand proofs, ordered offers | 175 | 36,466 | 393 |
| Ordered offers plus the two earlier offer modules as extra clients | 177 | 36,533 | 396 |

The last row includes both old and new offer proofs alongside the current file entry. A side-by-side migration of both SourceFile implementations with identical module names would need a separate joint elaboration. Keeping the historical encoder roundtrip instead costs 178 modules, 38,530 lines and 401 distinct imports. The actual compiler emits 397 project import occurrences for the 393 distinct edges in the current command/proof cone. The comparison changes research proof source only. [Closure and compiler facets](bindings.json) · [Prior reader-cut costs and duplicate-import explanation](../reader-import/README.md)

Run `python3 -B replay.py /path/to/lean-4.29.1/bin --product /path/to/879f38674/product`. A precompiled strong `reader-import` proof and its lower product can instead be passed in import order with `--tiers`. The verifier recompiles the changed modules, verifies source and facet hashes and actual direct imports in the 175-module command/proof closure, checks the kernel, audits declarations for standard axioms, regenerates the input files and runs the 14 file actions. [Replay](replay.py)

An independent replay copied the compiled sources and proof artifacts by value, ran a fresh kernel check, and traversed the actual project imports. Fresh originals exercised seven complete calls. On the two-spelling package, row 47 published 224, row 50 published 456, and reversing both subscribers still published 456. On the one-spelling package, row 47 published 224 and row 50 refused. The isolated size-456 named pool refused and size 457 published 456. Every refusal left the seeded destination intact. The five successes retained the declared values for their subscribers and loaded the sibling provider, returning 11. The initial independent loader check had put the output one directory above its provider. The repeated check put the output beside the provider as required by the package invocation. [Fixture and loader invocation](../../../native.py) · [Independent named-pool construction](../../named-bound.py) · [Direct import counter](../count-imports.py)
