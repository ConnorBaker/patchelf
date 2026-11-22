# Attaching evidence of what the emitted ELF reader returned

Use the existing `StoredNeeded.marked` in the lower `inspect`. Its result records the equality between the actual successful call and the returned value. A failed call returns the same string. Acquire the candidate's roles, distinguish a successful read with no role, then attach the acceptance result. Joining the two proofs constructs the original `Checked` value. The earlier source-role guard must run first, including when the emitted reader would fail. The theorem `InspectReview.matched` proves equality of the full dependent `Except` values for every input, spelling and mode. It covers the identity and retry cases by rewriting this call wherever their existing choosers invoke it. [Exact lower implementation and proof](Attach.lean) · [frozen original model](../../flag-publication/prepared-choice/stored-check-reuse/checked-choice/Certified.lean).

```lean
need (hasRequestRole s text) "no acquired DYNAMIC for requested path"
let ⟨some t,read⟩ ← StoredNeeded.marked (pathNameSource out) | throw "missing emitted path/name roles"
let ⟨(),h⟩ ← StoredNeeded.marked (accepted src s t text force out presentEmpty)
return ⟨out,t,read,h⟩
```

At the matched `3785b44c4` lower boundary, `versionSlotFrom` already uses `StoredNeeded.marked` on `pathNameSource` and `versionResources`. Reusing it changes no production import. The existing lower module reaches 40 project modules and 16,114 physical project lines on the frozen roster. Changing the original two matches to the two marked binds reduces `inspect` from nine to six physical lines, including the signature. The affected block from `accepted` through the existing unwrapped `checked` drops from 31 to 28. The caller and its success/refusal types remain identical. The proof compares actual emitted-reader results; it makes no new source-sufficiency or layout claim. [Roster ledger](../../flag-publication/prepared-choice/native-3785b44c4/main.json.gz) · [counts and observations](verified.json).

## What Lean supplies

In Lean 4.29.1 the `ExceptT ε Id` instance delegates `CanReturn` to `Id` at `.ok a`. In this application that predicate reduces to `r = .ok a`. A two-line adapter with an explicit universe specializes it, and `agrees` is proved by cases and reflexivity for every error and success, with no axioms. The fully spelled core calls also work at the actual reader and predicate. Lean exceeded 200,000 heartbeats unfolding ELF reader expressions when asked to infer the inline proof types. Locally marking the two reader definitions irreducible keeps the direct form within the same budget. The existing project helper needs neither adapter nor declaration attribute. [Actual 4.29.1 application](Direct.lean) · [frozen ExceptT instance](https://github.com/leanprover/lean4/blob/f72c35b3f637c8c6571d353742168ab66cc22c00/src/Init/Control/Except.lean#L333) · [Id instance](https://github.com/leanprover/lean4/blob/f72c35b3f637c8c6571d353742168ab66cc22c00/src/Init/Control/Id.lean#L71).

The WP library change at a46c2a6764 added a direct `MonadAttach (Except ε)` instance and its lawful instances. It appears in v4.35.0-rc1 and v4.35.0 and is present in v4.37.0-rc1. Its definition pattern-matches on the original result, returns the original error, and packages equality on success. The source in v4.37.0-rc1 supports a shorter spelling of the core operation. The executed ELF comparisons here used 4.29.1. No theorem about parser or loader behavior follows from the typeclass instance alone. [Introducing WP commit](https://github.com/leanprover/lean4/commit/a46c2a676424ca7b8ff15f1890f19e961cdc840d) · [4.35.0-rc1 direct instance](https://github.com/leanprover/lean4/blob/86c6347c75e39ec18c40e25ed2143b71a6e04a0a/src/Init/Control/Except.lean#L333) · [4.37.0-rc1 laws](https://github.com/leanprover/lean4/blob/0b77e12952ad39077d80d8bd6b66d601f225c321/src/Init/Control/Lawful/MonadAttach/Instances.lean#L47).

## One attachment at the entire check

A second implementation preserves the original `MappedPathSet.check` and attaches one witness to its entire returned result. From that successful result, `witnessed` derives an actual fresh role election and successful `checkElected` at the bytes returned. `erase` recovers the original operation including every error. `sameRights` proves the original elected check is equivalent to the candidate's acceptance predicate at those bytes. This variant reduces its local `inspect` to four lines. Retaining both original predicates, the fresh-witness extraction and the definitions needed to return the certificate costs 40 lines in the corresponding lower block. The 28-line marked design is smaller at the same accepted observations. The alternative's four-line runtime alone misses this cost. [Whole-check implementation and proof](Once.lean) · [equivalence of acceptance evidence](Bridge.lean).

The optional comparison code consists of 57 lines for the marked and core applications and their equalities, another 16 for the fully spelled core form, 41 for the whole-check alternative and its erasure, and 25 for its observation bridge. The replay adds 27 lines of Lean process controls and 20 for the axiom audit. These counts exclude the common frozen product, the original model, standard-library sources and the separate full product integration. [Reproducible checks](replay.py) · [source hashes, exact controls and kernels](verified.json).

## Refutations using actual readers

The controls start from the tracked 5,992-byte AArch64 GNU shared object. One derivative changes the dynamic section to PROGBITS and the dynamic segment to NULL. Its actual reader still elects a registered source with no dynamic role. A second derivative makes the dynamic section's string-table link equal the section count, producing a specific read error. An empty emitted byte array returns a successful read with no registered role. All four formulations reproduced each result byte-for-byte or error-for-error. Flattening the result through `toOption` would merge the distinct errors in this table. [GNU input](../../moved-versions/after-clean/one-import/plain.so.gz) · [fixture construction](replay.py) · [executable assertions](Cases.lean).

| Original and request | Emitted input | Observed result |
| --- | --- | --- |
| No dynamic role, nonempty path | Bad link | No acquired DYNAMIC for requested path |
| Same original, empty path | Empty file | Missing emitted path/name roles |
| Same original, empty path | Bad link | Missing linked string table |
| Registered normal source, existing path | Empty file | Missing emitted path/name roles |
| Registered normal source, different path | Original | Requested path or retained symbol/string meaning changed |
| Registered normal source, existing forced RPATH | Original | All 5,992 original bytes |

Run `python3 replay.py SDK_BIN FLAT_3785_PREFIX`. It checks the SHA-256 of the SDK compiler, original model and every project source and facet in the lower import closure, then compiles the five modules warning-free with default recursion and 200,000 heartbeats, runs Lean's kernel checker, audits every owned declaration, and reruns the six observations. [Original product ledger](../../flag-publication/prepared-choice/native-3785b44c4/main.json.gz) · [declaration audit](Audit.lean).
