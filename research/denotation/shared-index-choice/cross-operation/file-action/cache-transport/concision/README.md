# Carrying transported symbol identifiers through the real file action

The registered dependency-replacement action needs the surviving symbol identifiers after cache erasure. The original postcondition reads the final bytes at those identifiers. The initial state and every subsequent edit already use `StateT FlagFileState IO`. Storing the transported identifiers in that state removes two separate optional return values and restores the original unit-returning operations. The same ordinary body still restores the suffix, validates, and supplies the actual bytes to the existing publisher. The public bytes-and-identifiers adapter remains at that boundary. [State change](state.patch)

In the frozen 147-module program, the compatibility definitions `flagReplacement` and `flagRunActions` have no normal direct caller. Both have proof clients. The third wrapper `ordinaryPathBody` has three production calls. Removing names by a search for executable calls would invalidate independently checked proofs. With the state representation, both inner names remain, and the original unenrolled replacement action is definitionally equal to the literal prior action on the extended state. Its pinned Lean 4.29.1 proof reduces to `rfl`, including IO errors and ordering. Batteries' lawful IO instance drops out of this comparison. [Migration theorem](StateMigration.lean)

| Roots | Frozen returned identifiers | Same identifiers carried in state |
|---|---:|---:|
| Installed Main | 147 / 34,902 / 345 | 147 / 34,891 / 345 |
| Main and literal default-action equality | 149 / 34,972 / 347 | 148 / 34,907 / 346 |
| Main and CacheFileSource.qualified | 197 / 37,988 / 433 | 197 / 37,977 / 433 |
| Main and CachePublication.fromOriginal | 200 / 38,257 / 440 | 200 / 38,246 / 440 |
| Main, fromOriginal and literal default-action equality | 202 / 38,327 / 442 | 201 / 38,262 / 441 |

Columns give modules, physical source lines and distinct project import edges. Porting the final registered file proof changes its internal state equations and constructor literals, with no net change in its proof lines. The application of cacheActions in CacheFileSource is inside an erased proof. The original selector, enrolled resources, candidate indices, guards, published bytes, retained readings and exact file-action effect keep their definitions. CachePublication.fromOriginal still uses the original erasure plan; its implementation and RegisteredCase are unchanged. [Proof changes](proof.patch) · [Changed compiler bindings against the full parent](bindings-delta.json) · [Parent graph](../source-proof/bindings.json.gz)

Both genuine cache-directory orders passed the original-source qualifier and actual file publication at index 456. When cache section 2 is erased, symbol table 25 becomes 24; when cache section 28 is erased the symbol table stays 25. Each output is 133,264 bytes and matches the parent hash. The inherited seven ordinary-file cases and 22 cache-file cases also passed, including cache-owned and missing occurrences, identity requests, distinct successful indices and destinations preserved on refusal. The comparison consumed the existing VM and archived fixture producer. [Source and output checks](../source-proof/cases.json) · [Adversarial command matrix](../controls.md)

The change adds one field to every FlagFileState. Direct positional constructors require an additional argument even when their author gives the field a default. The normal caller starts a new state with an empty field for each file; an external caller reusing state after a previous operation can still see those older identifiers after a no-op. The signature of the internal `...For` operations changes. There is no all-input bisimulation between arbitrary programs over the two different raw state types. The default-action equality concerns the same extended state on its two sides. [No-op state law](StateScope.lean)

## Reusing the cache owner

A separate alternative passes the result of `ResolutionCache.cacheOwner` to the actual `removeWithProgramMap` and `prepareEdit`, then to the original transport callback. The dependent argument ties the supplied value to that exact input's owner, including an error result. This removes a second `view` and mapped cache-note election on a changed enrolled edit. The error can be consumed only after the existing edit and the guards on changed bytes, so cache-free recovery remains available. Both actual helper equalities compile, and the same seven ordinary and 22 cache cases passed. This strategy costs eight more installed lines than the frozen pair-returning implementation, 147 / 34,910 / 345, and touches the source reverse of ResolutionCache (20 modules). It adds no reduction to the public-proof totals above. No end-to-end speedup was measured. [Owner change](owner.patch) · [Helper equalities](Owner.lean)

The two calls to NeededReplacement.request take different arguments. The enrolled request observes the original full file; the run starts from FileTrailer.split's body on this path and other flag sequences can execute earlier edits. Likewise reopening at cache erasure cannot in general discharge the final replacement and publication check: an enrolled object can disappear at erasure, or survive there and constrain which replacement index may be written. The matrix exercises both cases.

## Replay

Use the frozen cache-transport product (452d67984 with its recorded facets) and the registered source-proof fixture paths. The driver copies sources and artifacts by value, applies the two state patches, checks the complete graph against the changed bindings and parent receipt, and runs the registered command on each supplied original. The optional flat proof prefix saves recompilation of modules outside the source reverse. Run the parent command matrices with the same state product for the other controls.

```sh
python3 -B replay.py "$SDK_BIN" "$TRANSPORT_PRODUCT" "$EARLY" "$LATE" --public "$PROOF_PREFIX"
```

The separate combined product adds one change in PackageObjectReads over the state patch, restricting objectLocationsWith to the enrolled table and symbol ordinals. It keeps the same 147 / 34,891 / 345 normal cost. The independent selective-reader proof owner handles its source eligibility and proof rebind. The separate joined ledger records the compiler inputs used for that work. [Selective reader patch](selected.patch) · [Joined production binding delta](joined-product-delta.json)
