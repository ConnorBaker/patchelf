# Residual reactivation versus upstream cleanup

**Upstream `--remove-rpath` clears the residual VALUE, but does not erase the old path string on these inputs.** The standalone removal preserves both. Separately, upstream path replacement can erase an unshared old string for Nix dependency cleanup. These are different policies and different inverse requirements.

## Exact copy-only comparison

Pinned upstream source is commit `2b4b49d36b62690860414dd127f567be4f1f3208`, `patchelf.cc` SHA `295861910f6e306d245558dd6a2da91418746b2e7e9e77debfc0df6ab054f9b4`. Tested oracle executable SHA is `9818bc61734123938ed3fdde397a7ee0cb2d453c8037a241717e67a88e02d4cd`. All commands modified private copies only; this subexperiment executed no ELF app, original or output.

| Source/requested old text | Standalone first DT_NULL VALUE | Upstream first DT_NULL VALUE | Old text retained by both removals |
| --- | --- | --- | --- |
| Generated provider, `$ORIGIN/first` | 168 | 0 | yes, file 2436 |
| Root's held-out input, `$ORIGIN/heldout` | 1522 | 0 | yes, file 132694 |

Provider standalone/upstream outputs differ by one byte (file 65344); held-out outputs differ by two bytes (195504–195506). Upstream outputs SHA are respectively `4c4db6f14b954ec41287d2df30cbaca68bbae6eda43d016c7ceb08501ed04708` and `d06af658f0b55390e434141c8623aa7ae891e134a1026f7c977a252a10f86967`. [comparison.json](comparison.json) pins source, standalone, output, commands, complete 16-byte old-row encodings and difference ranges. No other byte difference was found between each pair of removal outputs.

The actual frozen `TrailingReactivation.activate` source SHA `042ebb82482a409f8c0ccb04ea769c7d480ccc87e762c11b1fd21b2fe2d5fdb1` reads runtime headers/programs/DYNAMIC, requires two terminators and a pathless prefix, then reads the requested string **at the first terminator's residual VALUE**. It does not search the pool or recover discarded history. Its actual imported artifact matched the frozen snapshot before execution.

Actual standalone reactivation restores both source hashes exactly. On the upstream-removed copies, the same nonempty requests fail with `residual string differs from requested path`, exit 1 and no output. Pointer 0 instead reads the pool's initial empty string: requesting empty RPATH on the upstream-removed provider succeeds (output `ace098876fd50224ab4ac9837c180ad31a969ee1735ef5c8a8c5647eee376a2f`). [reactivation.json](reactivation.json) preserves all five actual commands/results. This refutes parity of this **particular residual-pointer reactivator** with upstream removal, not the feasibility of every no-history insertion/search method.

## What the pinned upstream actually does

`modifyRPath(rpRemove)` at 1861–1868 removes the resolution cache, calls `removeRPath`, then returns. `removeRPath` at 1798 calls `compactDynamic`; its line 1793 tail zeroes the entire removed 16-byte row. This explains the VALUE difference. The branch does **not** reach the X-taint at 1923–1927.

Path set/add/shrink continue through the shared-string check at 1907–1920 and X-taint unshared old bytes at 1923–1927 before writing the new text. The recognized references include DYNSYM names, selected dynamic string tags and Need/Def names (`forAllStringReferences`,2917 onward). Its same-string-end comparison accounts for suffix sharing. It is not a proof about arbitrary external consumers. A separate actual copy-only `--set-rpath /new` changes the provider's old 14-byte string span to `/new\0XXXXXXXX\0`; the old literal is absent afterward. [set-comparison.json](set-comparison.json) pins that output. This genuinely conflicts with preserving the obsolete-only old string for later residual reactivation.

`removeResolutionCache` at 2320–2326 explicitly zeroes discarded cache-note bytes because store references can survive removed headers. Neither tested fixture carries that cache; no claim that the two tested removals exercise this cleanup is made.

## External scanner and source-applicable policy choices

Available Nix source was inspected at commit `57b162a11bcf13902ab58d3303a0bfe0ac192b06`; the inspected files equal that HEAD. `RefScanSink` scans raw 32-character candidate store hashes, including matches across chunks (`references.cc`,17–57). `PathRefScanSink` obtains candidate hash parts from provided store paths and `scanForReferences` feeds it the NAR dump (`path-references.cc`,20–54). Thus making an ELF tag unreachable does not itself hide old content from this scanner. Candidate hashes and serialized artifact contents matter; an ELF role selector is not used. These fixtures use `$ORIGIN` text, not designated Nix store hashes, so **no actual Nix store-reference elimination result is claimed**. [source-pins.json](source-pins.json) supplies exact source/driver hashes.

Sufficient policy distinctions, not newly implemented guards:

- **Reactivation profile:** retain the residual VALUE, a complete next terminator, and the addressed requested string plus NUL in a successfully mapped source pool. The actual reactivator checks these source facts. Scrubbing that string or zeroing the pointer generally leaves this profile. Preservation for this elected future operation is a supported policy, not universal ELF validity.
- **Obsolete-only cleanup:** enumerate retained live string occurrences and complete read support (including suffix aliases, names/version references, selectors and any declared external/opaque observation). A simple sufficient byte rule gives scrub ownership only where obsolete bytes are disjoint from live support; equal-byte overlap may be preserved instead of rejected. Never classify a live shared suffix or its terminator as obsolete merely because the RPATH tag is removed.
- **Scanner-level elimination:** for designated obsolete candidate hashes, every serialized remaining occurrence must be removed or broken in owned obsolete support. Clearing just one old string cannot establish absence if another copy remains. If an occurrence overlaps retained live bytes, unconditional elimination and retention conflict for that profile; ownership/context or the elected cleanup promise must resolve it.
- **Cache/metadata distinction:** cache descriptor bytes, DYNAMIC residual VALUE and old path text have different supports and consumers. “Remove a path” alone does not choose all three byte policies. Upstream's ordinary removal and replacement already make different choices.

A reactivator supplied with a new path can potentially search an unambiguous surviving pool occurrence or allocate new text; that is a different implementation/domain, not disproved here. Exact old-byte restoration additionally needs enough recoverable data or saved history. No global inverse theorem, general alias solution, new admission restriction, production change or architecture selection is claimed.

## Reproduce

`compare.py --source SOURCE_WITH_PATH --standalone STANDALONE_REMOVED --upstream PINNED_ORACLE --out NEW_DIR` repeats the copy-only removal/difference check. Inputs and standalone outputs stay unchanged. It verifies the oracle hash. The provider inputs are reproducible through the parent `make-fixture.py` and actual Lean removal; held-out hashes are fixed in the report.

For the separate actual reactivation check, build the frozen 042ebb82 source closure and `ReactivateMain`, then run with explicit SDK/mathlib and coherent imports:

```sh
LEAN_PATH="$REACTIVATION_IMPORTS" "$PINNED_LAKE" env lean -DmaxHeartbeats=200000 \
  --run "$REACTIVATION_MAIN" INPUT NEW_OUTPUT rpath '$ORIGIN/first'
```

Use `runpath '$ORIGIN/heldout'` for the held-out pair, or `rpath ''` for the pointer 0 empty-text control. Paths in JSON are historical provenance; no temporary binary is embedded as a portable dependency. This package executes the owner-built Lean function and inspects its pinned source; it does not claim another independent full kernel/source-closure build.
