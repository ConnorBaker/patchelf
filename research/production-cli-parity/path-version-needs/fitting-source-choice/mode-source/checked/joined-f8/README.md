# Checked mode conversion on f8fa9433

The source-only converter proves actual success of both `replaceMultiplePathsBytes` and `MappedPathSet.check` for the emitted bytes. It also derives mode, decoded version requirements and imported-symbol observations, changed bytes, and readback at the registered write and retained spans. The original parser runs on each of the two ELF inputs in the driver. The proof statement and source qualifier are unchanged from 47a03cba. [47 source predicate and proof](../joined-47/README.md)

The direct coordinate selector retains the previous successful and failing results for arbitrary rows. Its client now uses the original source's ordered rows directly. This saves 37 proof lines. The two production changes in the theorem cone add one line in ClassPlacement and remove 13 in ResolutionCache. Including erased proofs, the complete 164-module theorem cone measures 33,597 physical lines, 49 fewer than 47 and 28 more than 198b29cb. The literal driver adds 12 lines. [Compiled selector comparison](../coordinate/README.md) · [Measured closure](verification/costs.json)

The product build has 117 compilation setups and 7,083 project bindings. The independent import check verified 214 direct edges and 856 facets within the 87 product and Cli modules used here. The joined research build recompiled 75 research modules and retained three after checking their complete transitive sources. A second replay verified all 165 modules, recompiled ModeChecked and its two clients against the registered hashes, and ran the kernel checker on ModeOutcome. [Product binding summary](verification/product.json) · [Exact checked imports](verification/product-imports.json.gz) · [Second replay](verification/independent-rebuild.log)

Both original split-DYNAMIC fixtures qualified in both modes for the requested `$ORIGIN/providers`. All four 196,977-byte outputs equalled the ordinary executable byte for byte. Across both inputs, the preferred provider returned 35, the alternate environment changed RUNPATH to 71, and forced RPATH still returned 35. The separate registered provider returned 99. Caching controls covered the CLI's declared NOTE bytes, its independently located symbol bytes, and the library's ordinary object. These finite ordinary-command checks and the pure fitting theorem have distinct scopes. [Native and cache interventions](../actual-f8/README.md) · [Original-file qualification](verification/cases.log)

In a checkout containing the referenced historical Git objects, the command below rebuilds the research sources against the verified f8 product and Lean 4.29.1. For an incremental run add `--imports "$FROZEN_RESEARCH_LIB" --rebuild ModeChecked`. The script checks the original compiler artefact hashes in either mode. [Replay](verification/replay.py)

```sh
python3 verification/replay.py --sdk "$SDK" --product "$PRODUCT/lean" --out "$NEW_DIRECTORY"
```
