# Selected 9c1 public continuation transfer

`SelectedOuter.public_from_allocator` concludes actual selected `setClassPath src raw true none page false = .ok out`. It reuses the exact `Outer.Source` original fast-path exclusions from 95a5add9f, freshly checked against selected 9c1ae41a. The public setter body is byte-for-byte source identical between 67896975a and 9c1ae41a. It rules out `replaceSlot` and the earlier appended-path transaction independently of that transaction's allocator outcome.

The **only allocator equation** needed is:

```lean
insertDynamicString cleaned raw 15 false none page false true (mipsPath:=true)
  = place cleaned
```

Here `mipsPathSource v src false = .ok cleaned`, and the previously certified continuation supplies `priorGrowth src raw 15 place = .ok out`. `place` is arbitrary. In the integrated source proof it is the previously proved allocator/placement, not a new target-success source predicate. No equality for earlier allocations or arbitrary inputs is required. The allocator owner separately proves this equation from the original SourceLayout profile; this packet does not duplicate or assert completion of that proof.

`SelectedObservers` extracts the exact 678 role, object, version and retain definitions. Three unconditional equations derive the actual selected observations, including first errors, for **all inputs**, not merely the five-page test profile. The selected role/world traversal is the existing `worldValues`; no reader or writer is added to production. Its continuation equation preserves the original guard order. The `.both` selector equality is derived from the exact old `phtWorlds` body by `worlds_both := rfl`; the newer linuxMain zero-sized LOAD policy is not claimed unchanged. The original scrub/residual definitions are unchanged and checked by replay. `SelectedDispatch` binds the continuation to the actual selected public caller. This is a compatibility/continuation theorem, not a replacement source-usefulness qualifier and not the entire Main/flag pipeline.

## Verification and scope

One selected lower was rebuilt and shared with the allocator owner: exact 9c1 source cone 53 modules / 19,152 physical lines / 112 import edges; all 25 affected source-reverse modules were freshly compiled, remaining native-bound 678 facets reused after full source/artifact/import verification. `Early` and the three new proof leaves compile strictly; `leanchecker Transfer` passes standard axioms. The original 95a public proof cone is 145 / 25,573 for PublicRole and is not claimed freshly rebound here.

The actual selected public control runs on genuine free/occupied originals (physical advance 0/65,536) × ordinary/counted X/Y requests. All six complete output bytes match the immutable 95a5add9f source-qualified outputs. The `Cases` driver obtains its historical continuation result by actual evaluation solely as a finite compatibility check: that check is **not** a new source applicability premise. The theorem itself accepts the previously established continuation certificate. No native build or guest run occurs. Existing version-profile exclusions (including provider REL) remain outside this claim.

## Cost and replay

Complete Transfer cone: 57 modules / 19,419 physical / 117 direct edges. The 267 charged comparison/proof lines comprise reused Early 73, selected observer/reference comparison 121, selected dispatch 53 and final transfer 20. Complete finite Cases cone: 58 / 19,465 / 118 edges. This is additive evidence, with no production retirement or concision claim. The earlier 95a source proof and allocator-transfer evidence are separate retained costs.

```sh
python3 replay.py --repo /path/to/patchelf-lean-rebased \
  --sdk-bin /path/to/lean-4.29.1/bin --base /path/to/exact-678-lower
```

The single automatically removed subset rebuilds selected source reverse, then the five proof modules and kernel, then the six package controls. An explicitly verified `--selected /path/to/tier` can reuse an already complete 9c1 source/lib instead. `product-bindings.json.gz` and `proof-bindings.json.gz` record every actual source/facet/import binding. Temporary absolute paths in receipts identify the historical measurement only. No full environment capture is performed.
