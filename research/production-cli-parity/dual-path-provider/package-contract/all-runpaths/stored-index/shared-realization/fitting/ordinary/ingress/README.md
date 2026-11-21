# Actual ordinary Bash winner

This is a native dispatch observation on exact source027bebb8545be85dd5e7c0b4a9b3732ae0ca28e6, executable SHA`24c5d45c323c4708c37ae4f0d29211352d25c00e5406c436d95a7b0a8ee3e768`. The original Nix Bash SHA is`7645d8a9d01ee94760f41a829ed77efd1fc248ad8ce55c5f4cc326761710d519`; the literal command is `--force-rpath --set-rpath '$ORIGIN/../lib' --output FRESH_DEST ORIGINAL`. [Source/native/argument bindings](receipt.json)

The [28-event exact-instruction trace](events.json.gz) distinguishes evaluation from selection:

1. `flagFile` reaches `preferredPathOutput` and `ordinaryPathInput`; `storedMode?` acquires the original file and the exact14-byte request.
2. The original-file `MappedPathSet.check` returns an error. `replaceMultiplePathsBytes` returns `.ok (.bytes candidate)`.
3. Inside `chooseSet`, the repeated original-file check errors, then the **first** `finish(candidate)` calls `check(candidate)` successfully. `finish` and `chooseSet` return `.ok` with the same candidate ByteArray pointer. Neither storage nor shortening fallback is entered.
4. `PathOccurrences.check` succeeds; `storedMode?` returns `some` of that same object. `restorePathOutput` and `preferredPathOutput` return it successfully. Consequently the actual preferred branch returns before `ordinaryPathBody`; that body and `flagPathResult` are not reached.
5. The same object is passed as output to `publishPathOrNeeded` and `publishFlagFile`. Both return successful IO, as does `flagFile`. The fresh destination's complete bytes hash to`dca3b4cc230c49e5d4554878ae26955794772363e3dc6507ec4eae79af65b7fc`; the original hash is unchanged. This is the previously recorded native/upstream result.

Selection follows the observed success of the first finish branch and actual `some` return, corroborated by pointer identity throughout the reached publication path. It is not inferred merely from a fitted-writer breakpoint or equal file hashes. Some return callbacks share a tail-call return site; their callback order is not interpreted as a separate source sequencing guarantee. The checker distinguishes the branches without requiring a fixed address or output layout.

The [canonical stage theorem](../../../../ordinary-comparison/corpus/new-spelling/public-source/executed/README.md) derives the fitted writer's bytes. It does not yet derive this full preferred/publication path from original-source resources. Relative to its `fromBytes` predicate, preceding missing facts are successful original `pathNameSource`, no suffix/cache/runtime cache, and empty retained program reads. Given those source facts, the substantive next post-writer obligation is the actual `finish` cleanup/check reading. Original-only read support and licensed writes must derive it; assuming that future check succeeds would not establish useful admission. Further actual validation, occurrence and publication gates also remain. This packet measures a real winner rather than adding another conditional public theorem.

The pinned shortened-DYNSYM comparator makes this distinction concrete: canonical selection and the lower fitted writer succeed, both source and fitted target validate, but the full027b command refuses while preserving the live mapped export. The old lower result is not promoted to this observation. That counterexample and the natural intact suffix-sharing discriminator are recorded in the linked canonical-stage packet and independent review; they were not rerun here. No extra control fixture or native editor was built.

`trace.py` uses read-only GDB breakpoints at `*symbol`, AArch64 argument/return registers and Lean4.29.1 object tags. It hashes the observed ByteArrays and checks constructor results. The source and runtime-header hashes are in the receipt. The [initial instrumentation output](events-initial.json.gz) and [debugger logs](debugger-logs.json.gz) remain separate: ordinary function breakpoints initially allowed GDB to skip a prologue and one recorded argument had been clobbered. The final exact-instruction trace corrects that; the initial script itself was not retained before editing. It is not used as the final argument witness.

Portable replay, on an AArch64 host with GNU GDB/Python and zstd, creates and automatically removes its private native/output scratch:

```sh
python3 replay.py --native VERIFIED_027B_NATIVE_OR_ZST --bash EXACT_ORIGINAL_BASH
```

The replay authenticates both operands, requires the28-event winner/control pattern and exact published digest, and rechecks original preservation. `--report FILE` optionally retains only the small trace/log report. It was exercised from this checked-in script on the recovered native; no source compilation or alternate CLI is involved. The88 borrowed product/Cli source/facet modules were copied and verified once, released immediately, then retired unused (90,263,552 bytes); the native debugger avoided expanding that tier into Flags. This adds evidence/readers, zero production code and zero new Lean proof modules. It is not a concision or full public useful-success claim.
