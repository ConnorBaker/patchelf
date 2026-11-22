# Retaining the whole initial object observation after the pool move

`Moved.Objects.allAt` returns a common successful value of the actual `initialObjects` on the source and the final cleaned file. Its caller supplies the shared final path/name election. On successful qualification, `retainedAt` composes that value with nominal relocation retention to prove the production `retainChanged` returns success on those same bytes. The constructor accepts the installed Conda libzstd FORCE move and refuses an original whose dynamic string-table index is itself an observed object. [Source and proofs](ExactObjects.lean) · [Observed results and audit](case.json) · [Shared reader](../CleanInput.lean).

### Source conditions

* **Declared symbols and structured markers.** The actual original reader elects the symbol list. The projected reader obtains the final list from the same section, owner and symbol-field selectors on the original assignment schedule. Both sets of file intervals satisfy their side’s bounds. The qualifier compares the ordered linker observations, including symbol table/ordinal, optional bytes and structured marker entries. This is a forecast of the complete linked observation through the source window reader. It may reject changed declared data immediately. [Declared selector and physical bounds](ExactObjects.lean) · [Definitionally identical symbol interpreter](../../moved-objects/README.md).
* **Mapped symbols and their physical file data.** Each role independently acquires its runtime symbol roster at the active table address and count supplied by its own hash observations. The source and final rosters must match in length and identity order. For every paired entry the actual source file observation equals the optional final assignment window. Runtime symbols have their own identity sequence; they can have memory without a declared file span. [Runtime acquisition](../../moved-objects/MovedObjects.lean) · [World, role and symbol traversal](ExactObjects.lean).
* **Mapped memory.** For each paired page world and each role, the qualifier applies the native sparse-payload theorem to every declared object and every runtime object. A matching object has equal length and readable source data. At each object-relative offset the predicted final LOAD mapping yields that byte, including zeros. This establishes successful target acquisition before comparing sparse values. Source and target coordinates may differ. World page labels and the ordering of observations must agree. [Initialized bytes and target acquisition](../CleanObject.lean).
* **Actual extent of the conclusion.** `retainChanged` also supports an identity shortcut and a source-cache-erasure case. This sufficient profile establishes strict equality of all returned initial object data and successful nominal relocation retention. The equalities do not require a shared physical backing for different ELF roles or equality of complete input/output files. [Source kernel](ExactObjects.lean) · [Relocation profile](../CleanRelocations.lean).

### Counterexample to automatic qualification

The unchanged installed source produced `.ok ()` from the whole source qualifier and from actual `retainChanged`. Setting one formerly empty local symbol in that original to denote the active DT_RPATH value leaves the cleanup source qualifier successful. The new whole qualifier refuses the symbol’s changed file data, and `retainChanged` reports `initial object data changed`. The reached CLI.moveOrdinaryPool fallback returns the same error on that original. The package case and the original mutation enroll the same request, `$ORIGIN/../lib` under FORCE. [Original mutation](../field-object.py) · [Actual mover and changed bytes](../CounterProbe.lean) · [Whole-source case driver](CheckJoined.lean).

### Size and time

| Import root on selected 74a206848 | Modules | Physical Lean lines | Project import occurrences |
| --- | ---: | ---: | ---: |
| Reached real cleanup | 178 | 36,046 | 392 |
| Nominal relocation qualifier | 181 | 36,185 | 397 |
| One paired initialized object | 197 | 37,437 | 423 |
| Complete initial objects and retainChanged | 200 | 37,653 | 429 |
| Executable whole-source test | 201 | 37,667 | 430 |

`ExactObjects.lean` adds 103 physical lines, including the two-list traversal using Lean’s `List.mapM_cons`. The traversal returns one value and both successful reader equations. It explicitly rejects an unmatched tail. Lean 4.29.1’s `List.zipWithM` normally stops at the shorter list. This proof imports the existing sparse-collector and nominal-relocation proofs, and retires no shipping code. The complete theorem adds 1,607 physical lines over the reached cleanup import, including the previously proved dependencies. [Auditable code](ExactObjects.lean) · [Lean’s zipWithM semantics](https://github.com/leanprover/lean4/blob/v4.29.1/src/Init/Data/List/Control.lean) · [Two new module bindings](leaves.json) · [Shared dependency ledger](../bindings.json.gz).

On this interpreted run under concurrent load, elapsed time through the original qualifier, fresh election and finished whole test was respectively 40.880, 72.067 and 99.840 seconds. The altered original took 39.600, 64.229 and 86.402 seconds. The final intervals include a separate ordinary evaluation of `retainChanged` to check the theorem’s conclusion. These are research-reader measurements. [Measured executions](case.json).

Run the [shared replay](../replay.py) with its existing five arguments and `--whole`. It authenticates the transitive inputs of the whole theorem and its caller, compiles all 23 added research leaves, checks the kernels, audits every owned declaration, and repeats both original-file cases.

A fresh portable replay authenticated the whole graph and reproduced both original-file outcomes in 72.113 and 93.779 seconds. Its temporary verification directory was automatically removed. After all borrowers released their by-value copies, removal of the owner’s tmpfs directory and locator freed 32,833,536 bytes on exclusively held inodes. Other hardlinks still covered 127,713,280 allocated bytes. [Portable results](replayed.json) · [Lease, incoming-link, process and storage checks](teardown.json).
