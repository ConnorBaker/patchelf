# Direct native interpreter edits validate emitted section extents

The source is `027bebb8545be85dd5e7c0b4a9b3732ae0ca28e6` on `5854b9385bb4af736aa706ef0b931d7f36fb23d9`. In the standalone direct interpreter branch of `flagFile`, an actual changed ELF64 little-endian image now uses `validateImageSections bytes target.elf (preservedEmptySegments := true)`. This preserves the previous treatment of inactive program descriptors. Section bounds, pairwise support and section-header table separation come from the emitted section headers. The parser still decodes DYNAMIC through its first NULL. The comments in Parser and Validate now distinguish typed loadability from emitted-image validation.

On the ordinary AArch64 executable, the DYNAMIC section declares 512 bytes and the decoded active portion, including the first NULL, uses 448. The three inputs use ordinary `.comment`, a zero-length `.comment` anchored at the last declared DYNAMIC byte, and a one-byte `.comment` at that address. The original programs all exit 42.

| Source geometry | Shorter interpreter | Equal-width interpreter | Force RPATH |
|---|---|---|---|
| Ordinary | Writes, guest 42 | Writes, guest 42 | Writes, guest 42 |
| Empty anchor | Writes, guest 42 | Writes, guest 42 | Writes, guest 42 |
| One shared byte | Repairs overlap, guest 42 | Refuses, preserves destination | Refuses, preserves destination |

The sole changed outcome against 5854 is the equal-width edit in the last row. Its earlier output still ran and still declared the overlap. The shorter request takes the allocating/re-encoding route on this source. The exact-width direct route preserves the section directory. Requesting the original interpreter writes the identical original under either revision on all three inputs, including the shared byte. The identity path bypasses the changed-output validation. This observation concerns the editor's stated geometry policy; the success of the guest on the shared-byte original distinguishes that policy from a runtime requirement.

## Source transfer

`InterpreterWire.rows` frames the actual section-header decoder using the existing `StoredNeeded.Licensed`, `emit_read` and `decodeShdr_eq_slice`. Every original row fits in the source; licensed writes may overlap those rows when the registered values agree. `WireFrame.support` (declaration `InterpreterWire.support`) proves the exact validation result reduces to the existing typed clauses with both wire support flags true, using original declared bounds, separation of file-backed sections and separation from the header table. `InterpreterWire.header` derives the shared decoded header for successful `parseImage` results under an original 64-byte header license. The three controls independently check the actual fitting writer's emitted bytes equal the licensed assignment. Only the original pairwise disjointness and the resulting wire validation fail in the occupied control. All three pass the remaining typed checks with inactive segments preserved.

Historical `InterpUseful.exact_useful` proves the class writer and section/kernel interpreter reads. Its original source predicate licenses a view and the fitting payload; it does not establish typed parse validity or global disjointness of independent sections. `InterpPublication.file_at` has an explicit foreign class/endian premise, which bypasses this route. The finite native `TinyInterpreter.routed` theorem assumes `rebindInterpreter? = .ok none` and follows the later encoded route. Neither historical theorem implies native direct publication on these three originals. The two new kernel-checked lemmas cover the extra wire checks for header-preserving exact writes. A complete native direct publication theorem also needs successful typed parsing, the remaining typed predicates and the ordinary interpreter/publication checks derived from the source. Writes changing SHT header fields require their own projected header values.

## Reproduction and cost

`replay.py` retrieves the pinned package generator from `b6d4423da`, verifies the source and both immutable native outputs against recorded complete observations, checks 472 imported compiler facets, freshly compiles both proof leaves, checks their kernels, and evaluates the source resources on all three originals. It expects the native AArch64 C compiler and loader used in the generator. The zero-length and one-byte positions are derived from the compiled file.

```sh
python3 replay.py --repo "$REPO" --sdk "$LEAN_4291_BIN" --lean "$NORMAL_PRODUCT/lean" --before "$NATIVE_5854" --after "$NATIVE_027B"
```

The normal build was incremental from an independent physical copy of the verified 5854 build. Lake rebuilt Parser, Validate, Flags, Main, Flags' native object and the executable; all 312 jobs completed. The flags object is the only changed linked input. The product diff has one executable line replacement and a net reduction of 27 physical lines in comments. The normal Main cone has 146 modules and 34,190 physical lines. The default library/CLI union has 159 modules, 38,725 physical lines and 426 selected direct imports. The research transfer lemmas add no shipping imports. `bindings.json.gz` binds the 283 tracked build inputs, 159 normal artifacts, 472 imported facets, compiler assignment records and linked objects. Inherited setup paths are normalized against the copied source root; `typed-deps.json.gz` gives direct imports on the actual candidate.

The first upstream report reached every invoked test and then failed to record its summary because the separate tracer script had not been copied. A second reporting attempt encountered the existing output directory. The final upstream run used the pinned tracer and a fresh output directory. The local run and the standalone invalid-input check used the same candidate executable. Both succeeded. See the final suite manifest for individual outcomes.

All 160 named cases match the frozen parent statuses. Upstream has 65 passes, 0 failures and 9 skips. The local suite has 85 passes, 0 failures and 1 skip. The property sweep has 25 passes, 0 failures and 6 skips. All recorded fixture hashes, script hashes, tool identities, skip reasons and property summary match the parent. The selected native SHA-256 is `24c5d45c323c4708c37ae4f0d29211352d25c00e5406c436d95a7b0a8ee3e768`. An independently decompressed copy matched that digest. The two-leaf proof graphs have 21 modules/44 direct dependencies and 35 modules/78 dependencies respectively.

For downstream direct-compiler consumers `all-present.gz` adds hashes for all 636 existing compiled facets of the 159 normal sources, including unused private facets. The original normal compiler assignments above selected 472 distinct imported facets. Recording additional artifacts does not add them to those assignments.
