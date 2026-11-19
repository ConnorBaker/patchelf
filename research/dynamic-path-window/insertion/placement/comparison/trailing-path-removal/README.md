# Trailing-path, fixed-capacity None comparison

This isolated trial removes a sole trailing RPATH/RUNPATH by changing its tag to DT_NULL. It keeps the residual word, file size, PT/SHT_DYNAMIC capacities, roots, LOADs, RELRO and pool unchanged. It deliberately supports a different source-order profile from first-path shifting or descriptor shrink. It is not selected research implementation or production code.

**Result:** source-only raw-construction totality and actual DYNAMIC-prefix readback are proved; four actual standalone checked None operations pass the existing full `CheckedGapInsertion.Effect`. A whole independently useful source-to-checked-success theorem and the proposed whole-`readBoundary` transport rule remain **open**. No support-only or finite result is labeled that theorem.

## Actual code and proofs

[`TrailingPathRemoval`](sources/TrailingPathRemoval.lean) uses the existing schema inverse and writer. `SourceProfile` requires the actual decoded rows to be `kept ++ [last]`, with `last` a path and no path in `kept`. This is a supported order/profile restriction, not ELF validity. It imposes no target, check or writer-WP premise.

- `construct_success` derives the last-row file bound from the actual source reader and proves raw construction succeeds, with unchanged size.
- `emit_kept` proves the SAME actual bounded `dynamicPrefix` returns `kept`. Surviving row reads replay their tracked support. The last row becomes the new NULL; no rows move and the old terminator is not replayed as authority.
- `emit_tag_frame` proves only the eight-byte tag column may change, despite emitting one typed 16-byte row. The residual word is equal by the actual schema column law, including potential aliases.
- `selector_without_last` and `opaque_without_last` prove actual downstream selector/relocation-window invariance. They project away the unrelated path occurrence, rather than require raw row equality. The opaque theorem concerns unchanged source bytes; it is not target payload transport.

[`CheckedTrailingRemoval.realize`](sources/CheckedTrailingRemoval.lean) reads the source Boundary, elects its source watch, constructs the tag change, reads the actual target Boundary and calls the existing certifier with `none`. Its returned subtype carries those actual reads and the unchanged full Effect. This is successful-result certification, not proved useful acceptance. It is a standalone caller, not an alias of the existing first-path removal implementation.

## Reproduce

First reproduce the consistent313 parent using the [useful insertion package](../useful-public-insertion/README.md). Supply its frozen source bundle and successful source-reverse build, plus the pinned Lean4.36.0-rc2 SDK and mathlib. The script rehashes all313 source/artifact pairs, compiles the three new leaves in dependency order, audits every owned declaration and replays the cases. It never executes an ELF as code.

```sh
python3 reproduce.py --bundle "$BUNDLE" --build "$BUILD" \
  --lake "$LAKE" --mathlib "$MATHLIB" --out "$NEW_OUTPUT_DIRECTORY"
```

The two small immutable inputs are under [`fixtures`](fixtures). The four positive sources are generated from original `a471922c…` by replacing its final RELACOUNT literal with RPATH/RUNPATH, pointing to already interned `shared` or empty text. This creates new independently decoded source fixtures; it does not claim preservation of the original fixture's RELACOUNT observation. The actual request is None in all cases.

[`replay.json`](evidence/replay.json) records the exact source hashes, request, commands, timings and outputs. All four pass the SAME actual source/target Boundary readers and full None certifier. Each changes only byte65376 and keeps size71216. The source contains a present path, including the present-empty cases; absence is not conflated with empty text. The residual path word is retained after it becomes part of the first NULL. The old NULL row and any residual bytes remain physically unchanged, but the new first NULL carries the former path word, not a transported old-stop residual. This is an explicit different termination realization policy; the current checked Effect does not observe that residual. No global obsolete-string/Nix cleanup claim is made.

The reordered insertion-output source `521174ad…` also has a sole trailing path, but its actual source watch election refuses with `unique adjacent allocated PROGBITS watch required`. This observed per-consumer admissibility counterexample is preserved in the same report. Raw trailing-path applicability is insufficient for this public context. It is not a reason to weaken the elected watch or claim insertion outputs inhabit this standalone profile.

## Reader-design blocker

The [source-pinned caller excerpts](evidence/caller-excerpts.json) identify the exact decomposition:

1. `DirectBoundary.readBoundary` lines37–43 calls `SharedDocument.decode`, then actual hash capture and definition capture.
2. `SharedDocument.decode` lines114–137 reads header/PHT/DYNAMIC, then opaque ranges, owned SHT/layout, Need selection and decode. Several later readers take the physical DYNAMIC rows as selector input.
3. `SelectedSymbols.select` lines21–46 elects DT_SYMTAB/DT_SYMENT from those rows. Hash/definition captures similarly consume the decoded Image. Their dependent output/provenance records are tied to that Image.

The successful source traversal's support includes the tag that must change. Whole-reader `GrowRead.replay` therefore cannot justify deleting it. Even after proving the nonpath selectors unchanged, unchanged file subreads must be replayed with their complete actual selectors/support, and the changed physical row list must be reassembled into the actual Image/captures and full context. `NamedImageAssembly.read_image` only assembles supplied target reader successes; it does not discharge this transport.

The compact improvement demonstrated here is the actual prefix/readback plus selector projection. It does **not** yet supply one reusable whole-Boundary congruence rule. Continuing by independently rebuilding SHT, Need, Def, symbols, hashes and context would repeat the previous per-consumer campaign. That expansion is held. A further design change must expose the actual reader's semantic dependency projection and consume it at this caller, rather than introduce target-success premises or a second decoder. The existing certifier module also imports insertion construction, so even this standalone None caller inherits that source cone.

## Costs and evidence

[Generated local source costs](evidence/source-cost.json) charge135 physical/124 nonblank lines for runtime+proofs,17/17 for the checked caller and11/10 for the CLI:163/151 total new local Lean source. The previous leading-shift runtime is46/38 and its prefix proof65/62; its separate shrink proof is37/36. These have different contracts, and no live source is retired. This is not a concision win.

[Actual import cones](evidence/import-cones.json) count the entire retained source dependencies: the raw proof root92 modules/11837 physical, checked caller117/14067, CLI118/14078. SDK/library source and external Python verification are separate. No whole-source savings or production retirement follows from a one-byte output change.

The portable reproduction fresh-built all three new leaves, with66 owned declarations, standard axioms only, warning-free/default200k checks. [All recorded new compilation bindings](evidence/new-bindings.json) match the consistent parent313 plus the ordered new leaves. This is not316cold or independent root verification. Original failed private attempts and the [dependent-build ordering correction](evidence/build-order-incident.json) remain explicit; the accepted reproduction rebuilt in dependency order.
