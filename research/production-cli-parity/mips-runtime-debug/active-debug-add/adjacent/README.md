# A bounded extension of the active MIPS DYNAMIC table

Product 35d369e2 adds 44 physical lines to d53fb8b4, whose in-place DEBUG edit added 34. The ordinary program reads both physical DYNAMIC declarations, uses the eight source bytes immediately following their common terminator slot, and updates both program sizes and the section size. The writer licenses these changes together with the DYNAMIC rows against the original file. The emitted order is DEBUG with value zero, then the previous active rows, then NULL. A moved MIPS_RLD_MAP_REL row adjusts its encoded addend for the eight-byte move. The identity arm still returns the original bytes when each elected DYNAMIC already contains DEBUG. The earlier d53 evidence and grouped-command controls are at 05f24cc8.

The executable capacity proof checks original table ownership, source-backed page extents and permitted assignments. It reconstructs the planned header and tables from those fields. These are sufficient resources for this placement. An additional section that declares the adjacent zero word excludes this placement even if its byte would be preserved. The public theorem uses an original filename read and the usual external logging, environment and publication IO outcomes. Exit.zero proves that the literal runFlags invocation returns zero and reopening the linked DYNAMIC section yields the ordered requested sequence. Referent.movedReferent proves the MIPS slot-relative address equation modulo the word width. The finite normal package controls additionally reopen both mapped roles in each elected page world. The proof of linked readback does not quantify over arbitrary independent remappings. The adopted source family retains the existing hash/version and class-specific licensing requirements.

CapacityInclusion.included preserves every old successful debug edit. DefaultFit proves that passing the default empty extent-field list to the shared retention helper gives its old result, including order and diagnostics, for every input. The extent is physically bounded. The C++ editor can also grow the table by moving other data. The earlier whole-file output of the old editor for --no-default-lib may put FLAGS_1 at a different ordinal.

## Replay

The integrator attempted the complete cold reconstruction on November 21 with the pinned SDK and lean4-cli revision. The original `lower.py` stopped at the compiled artifact digest for `Patchelf.Elf.Layout`. The source digest passed. The captured-facet replay below succeeded on its original lower tier. A fresh-source proof closure and its import bindings are being verified separately.

Use the repository containing the pinned research Git objects, its Lean 4.29.1 toolchain (sdk.txt), and lean4-cli at 7802da01beb530bf051ab657443f9cd9bc3e1a29. Extract this directory from the evidence revision. Set REPO, CLI_REPO, SDK, LIB and WORK appropriately. The 107-module product ledger records all 275 compiler-resolved project imports, source hashes, oleans and IR. A source-bound product library matching this ledger can be used directly. To reconstruct it under a new destination, run the following first command and set LIB to its lib subdirectory.

```sh
python3 lower.py "$REPO" "$CLI_REPO" "$SDK" "$WORK/product"
python3 fixtures.py "$REPO" "$WORK/inputs"
python3 replay.py "$REPO" "$SDK" "$LIB" "$WORK/proof" --cases "$WORK/inputs/free.so" "$WORK/inputs/neighbor.so" "$WORK/inputs/full-relative.so" "$WORK/inputs/owned-size.so" "$WORK/inputs/owned-padding.so"
python3 normal_cases.py "$PATCHELF" "$QEMU_MIPSEL" "$GUEST_SYSROOT" "$WORK/inputs" "$WORK/package"
```

Recorded replay used the source-bound product facets, freshly compiled all 18 proof and support modules against the captured hashes, and independently kernel-checked six roots. Source materialization for all 107 product modules was independently rerun with lower.py --sources-only. A second full product compile via the optional lower.py fallback was not run. The normal runner accepts a native executable or a command wrapper; normal-replay.json records the Lean VM command and the actual QEMU package guest. Both rejected edits left the preexisting destination sentinel intact. The original and every admitted edited package returned 46. The matching.json receipt checks exact output bytes against source certification. The selected native and upstream suites are maintained in the independent production-suite evidence.

The Main executable cone is 107 modules and 31,480 physical lines. The full IO return theorem Exit.zero is 122 modules and 32,208 physical lines; see cost.json for distinct roots and nonblank counts. The final product contains 78 more physical lines than the 9c1 baseline. Package these proof and replay files separately from the product.
