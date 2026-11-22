# Enroll the symbol occurrences that the package observes

A registered dependency replacement now passes its list of symbol IDs directly to the existing ELF object reader. The reader skips an unenrolled row before examining its symbol fields. It still checks the format, bounds and entry size of every symbol table. Enrolled rows retain their owner, address-limit, file and mapped-page checks. Other callers of the full roster keep their previous interpretation. [One-line reader change](product.patch)

For every byte array and enrollment list, if the previous reader returned a successful result, the selective reader returns the **same complete PackageObjectReads value**. Its internal roster is the original roster filtered by enrollment. Lean's `List.find?_filter` transports the first matching record, and the final traversal follows the caller's list, including repeated IDs. An earlier refusal can now become a success or give a different first error. The replay checks the literal previous reader against the authenticated source. [Roster proof](Select.lean) · [Acquisition theorem](Acquisition.lean) · [Previous reader](OriginalReader.lean)

## The published file

The ordinary state-carrying operation follows the enrolled symbols through cache-section removal. Both the intermediate and final object proofs use the selective reader. The original-resource qualifier derives the requested dependency observations, retained versions, original linked and per-page object values at the transported IDs, and default validation. Following a successful original read, the actual registered file action reaches the existing commit with those certified bytes. The final view independently returns an empty list from `runtimeCacheNotes`; the erased intermediate has its own empty-cache observation. Filesystem failures remain observable through the commit. [Registered effect and original conditions](../source-proof/README.md) · [State-carrying action](../concision/README.md) · [Two consumer proof changes](proof.patch)

Qualification uses original section/program/symbol records, permitted field assignments and the elected erasure geometry. It requires stable predicted locations for the enrolled objects. The stored replacement evaluates its name and word opportunities on the exact intermediate computed by the original erasure plan. The existing restore, note, validation and program-read resources are still required. The added final cache assertion introduces no further source guard. The theorem covers the standalone enrolled file action. Shell argument parsing and cache bytes outside the elected NOTE records are outside its scope.

| Original package | Subscribed rows | Erased section | New symbol table | Published SHA-256 prefix |
|---|---|---:|---:|---|
| Early cache | 47, 50 | 2 | 24 | b0937f28 |
| Late cache | 47, 50 | 28 | 25 | 9b46e637 |
| High object, early cache | 50 | 2 | 24 | c8ba0051 |
| High object, late cache | 50 | 28 | 25 | d175aad4 |

All four commands published 133,264 bytes. On the high sources, row 47's one-byte object and its owner NOTE and LOAD are above 4 GiB; row 50 reads the low byte of the first NEEDED operand. The full-roster reader rejected subscription to row 50 because of row 47. In the late-cache control, selecting row 50 alone or twice now chooses index 456 and retains its byte 200. Without enrollment the command chooses 224. Subscribing to row 47 still reports its extent failure; missing row 999 reports a missing occurrence. The earlier checks include crossed section owners and an enrolled occurrence that disappears at erasure. [Exact hashes](cases.json) · [High-object controls](high.log) · [Boundary construction](../roster-boundary.py) · [Crossed sections](crossed.log)

| Roots | Modules | Physical Lean lines | Distinct project import edges |
|---|---:|---:|---:|
| Main | 147 | 34,891 | 345 |
| Main and intermediate-coordinate qualifier | 197 | 37,995 | 433 |
| Main and original-resource publication | 200 | 38,265 | 440 |
| Main, original-resource publication and universal acquisition comparison | 203 | 38,418 | 444 |

The full-roster parent with the same final cache assertion costs 200 / 38,274 / 440. State carry removes 11 installed lines, while adapting the two proof consumers adds two, for a net reduction of nine lines. The separate acquisition comparison costs 153 lines in three modules and four edges. It adds no imports to the executable or to the file theorem. The earlier 38,246-line state checkpoint exposed absence only on the intermediate. The independent final-file assertion adds 17 lines. [Measured cones](cost.json) · [Joint delta against cc02b6822](joined-bindings.json) · [Comparison bindings](law-bindings.json)

## Replay

The joined executable applies the state and selective-reader changes to the 452d67984 transport product. Three normal modules and their affected proof clients were rebound. The driver checks all 200 source/facet records and compiler imports, the three separate comparison modules, fresh kernels and the four actual file actions. The earlier reader-only variant and its comparison retain their own bindings and controls. [State change](../concision/state.patch) · [Reader-only bindings](bindings.json) · [Earlier controls](prior.log)

From this directory, supply the Lean 4.29.1 SDK bin directory and the parent flat product verified by the cache-transport replay. Optional `--public DIR` reuses verified proof modules outside the source reverse. Without `--inputs DIR`, the parent fixture recipe regenerates the four originals using the archived cache builder.

```sh
python3 -B replay.py "$SDK_BIN" "$TRANSPORT_PRODUCT"
```
