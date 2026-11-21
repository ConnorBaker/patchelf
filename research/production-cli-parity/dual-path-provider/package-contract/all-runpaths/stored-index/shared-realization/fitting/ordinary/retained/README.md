# The ordinary fitted file satisfies the registered retained-role check

On the installed AArch64 Nix Bash, an original-source Lean qualifier now proves that the ordinary forced SET candidate passes `MappedPathSet.check`. It also proves that the old file differs from the requested meaning and that the emitted file has the same registered version demands and relocated import bindings. The proof uses the actual ordinary selector’s original slot and the actual checker’s linked and mapped observations. The Bash file emitted by the certified driver has SHA-256 `dca3b4cc230c49e5d4554878ae26955794772363e3dc6507ec4eae79af65b7fc`, equal to both ordinary command outputs. [Source qualifier](OrdinaryRetained.lean) · [Selector and file driver](VerifyRetained.lean) · [Original upstream comparison](../ingress/README.md).

For a selection `s`, the public equation reads `check src old text true (s.image {forceRpath := true} src text) = .ok (s.image {forceRpath := true} src text)`. The result includes the actual election `pathNameSource src = .ok (some old)`. The existing source qualification reconstructs each role's strings, declared and runtime symbols, scalar rows and retained dynamic policies from the original file and the proposed local assignments. It frames original relocation records and declared/mapped object payloads, follows the source version tables and replays the import binding computation. The theorem derives the emitted election and the checker result. The older versioned-branch `VersionSlot` requirement belonged to the earlier choice of writer. Its retained-role source proof already accepted independent assignment words. [Original checkedFromPlan](../../../../../../../../path-version-needs/fitting-source-choice/mode-source/ordinary-choice/typed-first-9459/source/ModeChecked.lean) · [Source reconstruction](replay.py).

The two assignments describe the original pathname slot, including its terminator, and the tag word when the original is RUNPATH. With the tag licensed against the slot they compute the exact ordinary `Selection.image`. The validity proof can import this equation alone. Both `RewriteFrame` and `RewriteSpan` occur in the existing fitting proof and the older retained proof. The joined graph binds one source and one compiler interface for each. The legacy version proof accepts a pool-span argument, constructed here from the selected slot's covered prefix. Its section reader currently discards that argument and elects every version section and its actual linked pool from the source view. [Shared assignment and equality](OrdinaryFitFields.lean) · [Complete compiler bindings](bindings.json.gz).

## Discriminating inputs

| Original and request | Result |
|---|---|
| Installed Bash `7645d8a9…`, requested `$ORIGIN/../lib` | Source pool begins at 70360, index 28076, original length 61. The complete source qualifier accepts. The real retained checker independently passes. The new driver emits the complete expected 1,178,480-byte file. |
| Same Bash with the first `Vernaux.vna_name` changed from 27988 to 28134, requested `$ORIGIN/../lib` | The version name now points to `lib` inside the old path. The same proposed assignments are refused by the original-source proof with `overwritten section version name`. The actual checker on those assignments refuses with `retained version requirements changed`. The complete driver refuses earlier, at the ordinary canonical selector, and leaves the destination sentinel intact. |
| GNU-ld AArch64 DSO with no DT_VERNEED, requested `$ORIGIN` | The original qualifier requires a unique version root in each elected mapped role. It refuses with `expected one duplicate`, including after actual canonical selection. The ordinary checker accepts the fitted output. The selected native command emits it, and the exported function returns 37 in both input and output. The proof restriction excludes a useful, valid edit. |

The version-name mutation retains the original PHT, SHT, symbol table, dynamic row and pathname encodings. Replacing the spelling scrubs the bytes enrolled by the version reader. A check limited to four dynamic string tags cannot detect this particular change. The DSO exercises the reverse distinction. A missing DT_VERNEED yields an empty demand set in the executable version reader. [Independent input recipes and assertions](cases.py) · [Control outputs](cases.log) · [Substage reader probe](RetainedProbe.lean).

We ran this source qualifier on all ten installed Nix and Conda files previously accepted by the ordinary scalar selector for `$ORIGIN/../lib`. It accepted all ten, and every complete emitted file matched both ordinary native editors. The fixed corpus has 42 files, including 20 with fitting new spellings. The other ten fitting inputs already failed scalar selection. The 1,193,048-byte libaws-crt-cpp qualified, but the Lean interpreter spent over two minutes on that invocation. Its declared dynamic symbol table contains 1,950 rows. That timing covers the interpreted driver and qualification. [Ten original and emitted hashes](corpus.json) · [Exact caller](corpus.py) · [Underlying 42-file census and upstream runs](../coverage/README.md).

## Reuse and measured cost

The earlier proof initially failed against 027b's reader-parameterized string APIs and its shared `observePathRole` interpretation. The revised role projection calls that same operation. An isolated retained proof kernel then passed, but a joint import with the actual file publication proof failed because the research and product versions both declared `DirectRelocations.required`. Direct product imports replace the copied relocation proof, view frame and row decoder, including a namespace adjustment for `CompactProof.decode_rows`. The separate `RolesLight.observe_eq` still supplies the case for projected ELF symbol uses on a mapped page world and an arbitrary result type. The product's `DirectRelocations.observe_eq` specializes its world to `none` and its observer result to a concrete pair. [Initial collision](initial-joint.log) · [Joint kernel input](JointModules.lean) · [Source changes](reuse.patch) · [Import substitutions](replay.py).

The selected results use default heartbeats and recursion depth for all 65 migrated research modules. Removing the original linter suppressions exposed stale simp arguments in two files. Correcting those arguments restored warning-fatal compilation. The actual joined module, both shared roots and the file driver passed the kernel checker. The declaration audit found only the standard three permitted axioms across all 2,264 declarations owned by the 79 research modules in the joined source implication. Older product and shared-proof imports retain their separately documented provenance. [Corrections](default.patch) · [Audit source](Audit.lean) · [Per-module counts](owned.log) · [Default-limit compiler bindings](bindings.json.gz).

| Endpoint | Modules | Physical Lean lines | Direct project imports |
|---|---:|---:|---:|
| Historical source checker on the selected product, with three copied modules removed | 123 | 23,652 | 236 |
| Shared ordinary assignment equation | 105 | 28,705 | 246 |
| Joined ordinary selection and retained-source qualifier | 173 | 33,771 | 367 |
| Callable original-file driver | 174 | 33,784 | 368 |

These totals include transitive product, proof and library source. Retaining the registered version, symbol, object and relocation observations adds 5,066 lines to the shared assignment equation's actual import closure. This establishes a useful retained-check theorem for the ordinary writer and retires zero production code. Subsequent cleanup, public validation, command publication and destination I/O have separate obligations. [Mechanical costs](costs.log) · [Binding walker](bindings.py).

## Replay

Use the frozen Lean 4.29.1 SDK, an authenticated flat 027b product prefix, and the joined fitting prefix rebuilt on those same product interfaces. The default replay reconstructs the historical research text from its recorded source hashes, applies the two reader changes, replaces the three copied modules with their product imports, compiles at defaults, kernel-checks and verifies each reachable source, compiler interface and immediate imported binding against the receipt. [Historical source authority](../../../../../../../../path-version-needs/fitting-source-choice/mode-source/ordinary-choice/typed-first-9459/README.md) · [Parent fitting proof](../README.md).

```sh
python3 replay.py --sdk "$SDK_BIN" --lower "$PRODUCT" --fitting "$FITTING" --stage "$EMPTY_STAGE"
python3 cases.py --sdk "$SDK_BIN" --lower "$PRODUCT" --compiled "$EMPTY_STAGE" --fitting "$FITTING" --bash "$BASH_FILE" --native "$PATCH_ELF_027B"
```

With those same three compiler prefixes on `LEAN_PATH`, run `python3 corpus.py "$SDK_BIN"` to repeat the accepted-original corpus comparison.
