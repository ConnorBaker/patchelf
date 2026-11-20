# Dedicated cache invalidation without index compaction

Isolated alternative on `d08b074f4215fade2aac7170cfb4334980a8b6e3`. This is **not an elected production migration**. No native build, whole suite, or new loader/reference-scanner run was performed.

The ordinary invalidation entry point now tries one source-qualified local realization: scrub the single cache record, replace its dedicated SHT_NOTE row with SHT_NULL and its dedicated PT_NOTE row with PT_NULL. All three writes use the existing `StoredNeeded.emit` and its source byte licence. Counts, positions and surviving indices stay unchanged. The identity program-index transport is returned to the existing caller. Existing compaction is retained as `compactWithProgramMap` for comparison, but is not a fallback in this candidate.

`stableRemoval` uses the actual original `cacheOwner` (including page-world NOTE election), ELF64 little-endian format and original section/program tables. It acquires other header rows, section payloads, independent nominal program payloads, and the other actually mapped NOTE areas as byte readers. `Licensed` permits equal-byte overlaps and declines changed ones. It also declines an original sh_link, flagged sh_info, ordinary symbol section index, GROUP member or extended symbol index that denotes the erased cache section. These source checks are realization/profile restrictions; they are not a complete model of every ELF consumer.

Zeroing a header destroys that cache-section/segment referent even though the numeric slot survives. The requested invalidation does not authorize damaging a retained edge to it. Shared/packed notes, named-only/dormant notes, failed byte licences and edges to the erased cache decline here. This intentionally narrows the old invalidation domain; retaining that domain requires a separately justified safe compactor or another realization. The old function's fallback cannot discharge this obligation.

## Actual results

The input is the installed Nix library-derived declared-reference source from root's [independent stable witness](../installed-nix-version-needs/new-spelling/cached-original/info-link/README.md), committed as `e2f42723`. Its flagged `.appinfo.sh_info=39` refers to `.dynsym`. The prior compactor leaves 39 pointing to `.shstrtab`; this alternative retains the DYNSYM at 39. Its active cache was section 38/program 11.

| Check | Result |
| --- | --- |
| Pure actual constructor, then fresh actual `parse`, `view`, `runtimeCacheNotes`, `retainedNotes` | success; counts and other NOTE meanings unchanged; no active cache |
| Constructed intermediate bytes | SHA-256 `515555a6534bcf4c2cdabf617a577eaace36672f0d598e146a063adf446dbea4`, identical to independent manual witness |
| Entire ordinary `runFlags --set-rpath` from the original cached source | success; output SHA-256 `3caefa450ee5e9ca45f0f6a403f9353302703fc1e11963e0c869796528619e03`, identical to the independent Lean/upstream outputs from that intermediate |
| Pure source controls | 8/8: dedicated and live flagged survivor admitted; equal one-byte header overlap admitted; changed overlap, erased sh_info/sh_link/symbol edge, and shared NOTE declined |
| Entire ordinary SET and SET+`--build-resolution-cache` on each of three erased-edge sources | 6/6 refuse; original source hash and pre-existing destination sentinel unchanged |

The first comparison `30aaa6de` retained the old fallback and did **not** establish whole-command edge retention. It is preserved as failed design evidence. The final candidate removes that escape. The positive whole ordinary action was rerun on both coherent candidate closures and emitted the same bytes. The eight controls above concern the stable constructor; only the explicitly listed six refusal cases and positive setter reach the full flag handler. Do not transfer pure refusals to every public operation.

All 19 affected project imports through `Patchelf.Main` were rebuilt as Lean artifacts from the established d08 parent, without generating/linking C. `reverse.json` lists them. The final actual caller still has 105 project modules: 29,486 physical lines versus 29,410 on d08, **+76**, no new import. The old compactor remains live source in this comparison, so no retirement or net concision gain is claimed. Parent artifacts are prerequisites, not claimed freshly rebuilt here; this is not a new independently authenticated native executable.

## Source theorem and remaining obligation

`SourceLaw.stable_useful` strictly compiles on Lean 4.29.1 with only the standard three axioms. From successful **original-source** `stableRemoval` qualification it derives actual `removeStable` success, equal file size, every acquired reader's original bytes, and the actual emitted all-zero bytes of the two elected rows and record. Qualification checks proposed fixed zero assignments against original consumers. It has no future target/check/WP premise.

This is a useful pure write/frame theorem. **Generic NOTE re-election and useful success of the entire ordinary action remain open.** The ordinary wrapper additionally reopens the actual output, requires cache absence and compares other NOTE meanings; the existing path publisher retains its other registered observations. Finite success of those checks is recorded separately and is not assumed in the source theorem. Broader mapped consumers, unknown index edges, raw table/count observers and arbitrary ELF validity are not proved by the local frame.

The root witness's native provider, real reference-scanner and cache-rebuild controls remain independent evidence on exact matching bytes, not runs performed by this packet. Its two independently edited outputs both rebuild an active NOTE at segment 14, with total program counts 15 and 16 respectively. Rebuilding therefore need not preserve the new NULL slots or counts. Stable invalidation preserves unrelated original indices at this stage, while compaction can produce a smaller table. Neither layout is the package request's universal denotation.

Historical search found dormant activation and normal compaction, plus runtime-only invalidation research, but no existing production dedicated-header inactivation constructor. The source frame and writer reuse the existing word licence; no alternate ELF decoder/backend was introduced.

## Replay

Supply the original fixture pinned in `receipt.json`, Lean 4.29.1 and a coherent d08 import tree. `reverse.py LEAN PARENT_IMPORTS CLI_IMPORTS NEW_DIR` copies that tree and rebuilds every affected source through Main. Then:

```sh
LEAN_PATH=NEW_DIR/imports:CLI_IMPORTS LEAN -DwarningAsError=true SourceLaw.lean
python3 controls.py ORIGINAL LEAN NEW_DIR/imports CLI_IMPORTS NEW_CONTROLS
python3 ordinary.py LEAN NEW_DIR/imports CLI_IMPORTS NEW_CONTROLS 'EXACT_REQUEST' NEW_ORDINARY
LEAN_PATH=NEW_DIR/imports:CLI_IMPORTS LEAN --run FlagsCheck.lean \
  --set-rpath 'EXACT_REQUEST' --output OUTPUT ORIGINAL
```

Run from this packet directory, using absolute external paths. `ordinary-v1.json` pins the exact request and original positive invocation; `ordinary-final.json` records the final rerun. `controls.json`, `ordinary-closed.json` and `receipt.json` retain exact observations and hashes. The public `--build-resolution-cache` alone may validly return an already-matching source unchanged; the erased-edge tests intentionally compose it with the genuine path edit that requests invalidation.
