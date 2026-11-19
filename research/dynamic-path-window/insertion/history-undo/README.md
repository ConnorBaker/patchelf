# History-aware certified insertion and exact undo

EditWithUndo.lean is the public executable operation and useful-source theorem. It calls the same actual TypedGapInsertion.realize, returns its actual middle bytes and the saved original. Its return certificate carries actual source/middle reads, source watch election, full forward/inverse Effects at that same watch, and exact reconstruction. It does not implement standalone None.

Selected base: ordinary313 manifest c869a282b60967c860cde02e989b056c07f0fb0503e358fa8229bcefc7698f9b. Compile EditWithUndo then HistoryUndoMain as source-reverse leaves in that existing consistent build. Add both to the source/artifact manifest using the handoff pins. The runner accepts any bundle/build using the standard manifest.json + result.json + sources/ + olean/ layout and verifies their selected hashes, pinned Lean/mathlib, original input hash, every expected insertion hash, every exact undo, diagnostics and exit status.

```sh
python3 replay-history-undo.py --bundle BUNDLE --build BUILD --lake PINNED_LAKE --mathlib PINNED_MATHLIB --input BUNDLE/original-no-spare.elf --out NEW_OUTPUT_DIRECTORY
```

Both canonical313 and selected ordinary313 tests passed all four mode/text cases. The latter two proof/client leaves were freshly compiled and all-owned audited; this is not an independent full315 joint build. The new pair adds113 physical/106 nonblank Lean lines,22 owned declarations; no retirement. Runner source costs are separate in handoff.json. Runtime stores the original and adds one source Boundary read; undo itself does not decode or write an ELF file. This lower-bound control cannot replace a standalone deletion proof or demonstrate actual extent shrink.

To assemble a source-only bundle from the exact selected parent source distribution:

```sh
python3 assemble.py --parent ORDINARY_313_BUNDLE --out NEW_HISTORY_BUNDLE
python3 NEW_HISTORY_BUNDLE/build.py --lake PINNED_LAKE --mathlib PINNED_MATHLIB --root HistoryUndoMain
python3 NEW_HISTORY_BUNDLE/replay-history-undo.py --bundle NEW_HISTORY_BUNDLE --build PRINTED_BUILD_DIRECTORY --lake PINNED_LAKE --mathlib PINNED_MATHLIB --input NEW_HISTORY_BUNDLE/original-no-spare.elf --out NEW_REPLAY_DIRECTORY
```

The inherited builder supports a fully fresh ancestor closure, all-owned audits and joint-import checks. The assembly script accepts the exact ordinary313 manifest identified above, verifies every parent source and both added sources, and refuses an existing output directory. Owner evidence used a bounded two-leaf source-reverse rebuild from the verified parent instead of rerunning the whole closure. The supplemental pair has no changed-source reverse dependents in that parent.
