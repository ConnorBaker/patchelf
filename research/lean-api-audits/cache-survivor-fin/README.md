# Survivor ordinal: Fin equivalence challenge

Disposition: **retain the current Nat implementation**. `Fin.succAbove` is exactly the right bounded embedding, but the tested actual consumer requires more conversions and does not retire the unbounded optional-read API. This is not a semantic objection to Fin, nor a claim that no future Fin-first interface could improve the caller.

Four strict modules compile on recovered Lean 4.29.1:

* `FinTrial`: the executable shape of Mathlib's `Fin.succAbove`; its scalar value equals the production `CacheRoles.originalIndex`, and the existing actual `Array.eraseIdx` optional reading commutes with it.
* `Consumer`: the exact local source-index construction from `SourceRows.sourceSurvivors`, its Fin replacement, pointwise equality, and equality of the actual `old.sections[...]` consumer. No alternative section decoder is introduced.
* `MathlibTrial`: actual imported Mathlib `Fin.succAbove` is definitionally the trial function; the same section-consumer theorem compiles using the library definition.
* `EquivTrial`: actual `finSuccAboveEquiv` and inverse compile and execute (forward ordinal 1→2 around removed 1; inverse 2→1). There is no noncomputable equivalence or runtime choice substituted for the Nat operation.

The compatible existing Mathlib checkout is `5e932f97dd25535344f80f9dd8da3aab83df0fe6` (4.29.1); the ordinary installed checkout is 4.36-rc2 and was not used. `receipt.json` pins the sources, artifacts and immediate imported objects used by this narrow experiment. It is not a new full-product ancestry audit.

## Optional failure is observable

The existing `compact_reference` quantifies an arbitrary compact Nat, including out-of-bounds values. For `[10,20,30]` with index 1 removed, compact index 2 reads `none`. Converting 2 using `Fin.ofNat 2` wraps to 0 and reads `some 10`. Both outcomes are compiled propositions in `FinTrial`. A checked `Nat → Option (Fin n)` conversion preserves the failure; silently wrapping or clamping does not. Valid finite survivor indices alone have no such mismatch.

## Caller and cost

The actual frozen `IndexBindings` is 57 physical lines, source SHA `606b211a391ce558eaeadc9069e729c08c8bd79e1d9cb18ce33bfefa69ef42f6`. The inspected ongoing `SourceRows` snapshot is 164 lines. Its original local bounded-map construction takes three lines; the Fin version takes four plus a two-line scalar-agreement fact and modifications to injection, first-row and shstrndx-route proofs. The whole draft grows 164→167 lines, keeps the original 57-line API and adds the trial definition/import. It provides no demonstrated retirement.

The inspected full SourceRows baseline itself had an unresolved array bound at the row proof. A common local explicit-bound repair advances both trials but exposes unfinished shstrtab cases; the Fin trial also needs local dependent-elaboration repairs. The full drafts are preserved as failed evidence, not selected callers or savings. The compiled `Consumer` isolates the actual relevant source-section expression with all bounds explicit. Thus no full-source caller equivalence or useful-source acceptance is claimed for the failed draft.

The four successful diagnostic modules total 79 physical lines; they are experiment cost, not proposed production additions. `library-cost.json` separately follows actual compiler imports in the existing compatible library: `Mathlib.Data.Fin.SuccPred` brings 526 non-SDK library source modules/104,645 physical lines, and the equivalence root brings 544/111,742. These external-library inventories are not authored-product lines, do not count SDK sources, and were not freshly compiled by this experiment. The actual consumer already imports the Nat leaf; adding the library does not by itself remove that leaf or the checked-conversion obligation. The rejection is based on the actual adapters/no retirement, not library size alone.

## Reproduction

Run `replay.py --sdk SDK --mathlib MATCHING_MATHLIB --imports INDEX_IMPORTS --imports VALIDITY_IMPORTS --imports CACHE_IMPORTS --imports F8_IMPORTS --stage EMPTY`. The script copies the four exact diagnostic sources, compiles them strictly in dependency order and evaluates the two equivalence directions. Parent imports are explicit. `failed/` contains unselected whole-caller attempts and their diagnostics; no production/native build or mutation was performed.

### Complete section-survivor consumer

The source-validity producer subsequently compiled in full. Root replayed all four comparison modules, then compiled the complete actual 164-line section-survivor consumer with the imported Mathlib `Fin.succAbove` in place of its bounded index construction. Both complete module variants now pass strict compilation. The Mathlib version takes 168 lines, retains the original Nat witness for header alignment and still uses the optional array API. One additional line projects a dependent witness explicitly after elaboration rejected the original pattern binding. These are matched counts for this module. No whole-public-closure reduction has been established.

Apply [the exact patch](full-consumer.patch) to [the verified input](../../production-cli-parity/installed-nix-version-needs/cache-bearing-original/source-validity/source/SourceRows.lean), placing the result in the four-module replay directory as SourceRowsMathlib.lean. Compile with the same SDK, Mathlib and project imports and `-DwarningAsError=true`. [Source hashes, generated artifact hashes and compiler diagnostic](root-full-consumer.json)
