# Held756: corrected build provenance

This independent review concerns only Git `756c02e7a3f731677b7adf4a710ee98da733fc23` and executable SHA256 `6f92241aa6c95459090cda93b7d1d9535675402f8e526cd24c257ef027cc9b44`. It does not select this implementation or transfer any result to later raw-operand, composition or split-table patches. Their executables and suites need distinct receipts.

The original full-clean195 build preserved98 source/public-artifact hashes, source archive and executable. Before review, the implementation worktree had already advanced. The reviewer reserved97 matching public modules and485 facets, but two compiler traces were successor-bound despite identical public artifacts: Flags imported a changed ClassSoname facet; Main recorded its changed transitive imports.95 other trace input records match after root-path normalization. These are post-freeze forensic observations, not an original complete compiler snapshot.

The owner extracted the original archive into `/tmp/patchelf-soname-756-review`, removed every facet for ClassSoname→CLI.Flags→Main, and rebuilt all defaults. A first missing root-version include failed and was retained; adding the unchanged version file allowed reconstruction. Independent review checks all98 sources against Git, all98 public artifacts and the executable against the original receipt,98 compiler SDK records, and5,160 setup-bound import facets against the reconstructed coherent world. The retained95 have identical source and compiler inputs; the three fresh reverse dependents supply corrected binding evidence. This is a reconstructed reverse build, not a second cold build or retroactive recovery of original compiler records.

All6 unique imported Cli facets (48 binding occurrences), plus all10 extant Cli compiler facets, match trusted136f2c8e. Pinned Lean4.29.1 executable SHA is recorded in supplement.json. Setup paths inherited from the old worktree are checked by actual facet content; paths alone are not evidence. No public-artifact equality shortcut is used to exempt reverse dependents.

| Census | Files | Physical | Nonblank |
|---|---:|---:|---:|
| All tracked Lean sources incl auxiliary/tests/config |103|31044|27976|
| Patchelf source tree |99|30980|27918|
| Default compiled library+CLI |98|30889|27840|
| Actual Main compiler import closure incl meta imports |86|25278|22645|

SpliceSimprocTest is source-only in this default build and excluded from the actual executable. Trusted136's98 setup records instead included that test and lacked ClassSoname; equal counts do not imply equal source sets. The twelve default modules outside Main are enumerated in review.json. Counts include proof source; external Lean/Cli and C support are separate.

No semantic, malformed-input, upstream-parity or selection acceptance follows from this binding review. See review.json, supplement.json, compiler-records.json and compressed bindings/original receipt. The original temporary forensic workspace is `/tmp/patchelf-756-binding-review-k00lpvpv`; seal.json binds its supporting records, including the original source archive and failed-attempt evidence. The compact publication intentionally omits compiler artifacts and binaries.
