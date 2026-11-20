# Checked mode conversion on f8fa9433

The source-only converter proves actual success of both `replaceMultiplePathsBytes` and `MappedPathSet.check` for the emitted bytes. It also derives mode, decoded version requirements and imported-symbol observations, changed bytes, and readback at the registered write and retained spans. The original parser runs on each of the two ELF inputs in the driver. The proof statement and source qualifier are unchanged from 47a03cba. [47 source predicate and proof](../joined-47/README.md)

The direct coordinate selector retains the previous successful and failing results for arbitrary rows. Its client now uses the original source's ordered rows directly. This saves 37 proof lines. The two production changes in the theorem cone add one line in ClassPlacement and remove 13 in ResolutionCache. Including erased proofs, the complete 164-module theorem cone measures 33,597 physical lines, 49 fewer than 47 and 28 more than 198b29cb. The literal driver adds 12 lines. [Compiled selector comparison](../coordinate/README.md) · [Measured closure](verification/costs.json)

The product build has 117 compilation setups and 7,083 project bindings. The independent import check verified 214 direct edges and 856 facets within the 87 product and Cli modules used here. The joined research build recompiled 75 research modules and retained three after checking their complete transitive sources. A second replay verified all 165 modules, recompiled ModeChecked and its two clients against the registered hashes, and ran the kernel checker on ModeOutcome. [Product binding summary](verification/product.json) · [Exact checked imports](verification/product-imports.json.gz) · [Second replay](verification/independent-rebuild.log)

Both original split-DYNAMIC fixtures qualified in both modes for the requested `$ORIGIN/providers`. All four 196,977-byte outputs equalled the ordinary executable byte for byte. Across both inputs, the preferred provider returned 35, the alternate environment changed RUNPATH to 71, and forced RPATH still returned 35. The separate registered provider returned 99. Caching controls covered the CLI's declared NOTE bytes, its independently located symbol bytes, and the library's ordinary object. These finite ordinary-command checks and the pure fitting theorem have distinct scopes. [Native and cache interventions](../actual-f8/README.md) · [Original-file qualification](verification/cases.log)

In a checkout containing the referenced historical Git objects, the command below rebuilds the research sources against the verified f8 product and Lean 4.29.1. For an incremental run add `--imports "$FROZEN_RESEARCH_LIB" --rebuild ModeChecked`. The script checks the original compiler artefact hashes in either mode. [Replay](verification/replay.py)

```sh
python3 verification/replay.py --sdk "$SDK" --product "$PRODUCT/lean" --out "$NEW_DIRECTORY"
```

Both pre-cached originals also qualify on this exact f8 checker for their byte-for-byte registered raw requests. Their stationary outputs equal the 47 proof outputs. Across the original, stationary and ordinary forms the obsolete store key appears twice, once and zero times respectively, in both the CLI and the library. The remaining occurrence is inside the still-mapped original Nix cache note. All six installed-loader comparisons succeed. Both edited forms select the intended private provider, distinguished from the original by inode. The proposed cache-aware loader's six successful library listings agree. Full application execution with that older loader fails on originals as well as edits. This example distinguishes pure checked conversion, whole-file reference cleanup, and runtime selection in the tested installation. [Source and emitted bytes](verification/cached-stationary.json) · [Cache consumer and native discrimination](../cached-provider/README.md)

For a cached original, write the registered request to `REQUEST` as raw bytes and choose a new output path. With `LEAN_PATH` set to the checked f8 research imports, run the driver below. The published native-control receipt records both ordinary output hashes.

```sh
lean --run ../joined-47/verification/CacheProfile.lean "$ORIGINAL" "$REQUEST" "$PROPOSAL"
```
