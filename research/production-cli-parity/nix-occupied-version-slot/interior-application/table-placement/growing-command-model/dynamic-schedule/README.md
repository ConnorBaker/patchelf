# Actual typed DYNAMIC placement schedule, 6e

`FixedOrigin.PlacedDynamic.placed_rows` proves the actual `TableResources.placed` DYNAMIC rows from the original typed edited DYNAMIC and pool selectors. The exact schedule is:

```
(syncDtStrsz editedRows editedPool.bytes.size.toUInt64).map
  (placedAddress original (backing resources))
```

`backing` is exactly the actual masked/shared growth with the original PHT location and retargeted program rows, before address synchronization. The proof consumes the existing masked growth size/content law, derives the actual DYNAMIC selector/content equality, uses the actual custom address-map helper, and reuses `RelocateSymbols.dynamic`. It does not replace the production writer, assume proposed-tape equality, validate a future target, or assume future observer success.

`placed_index` preserves the edited elected DYNAMIC index. `placed_content` gives the actual final `.dynamic` content at that same original selected index. These laws hold for every page option, existing `TableResources`, edited pool/DYNAMIC selectors and selected index; no extra numeric result check is an applicability premise. Original→edited RUNPATH-row semantics and emitted-byte interpretation are separate consumers of this typed schedule.

`MaskedContent.lean` is the canonical single source for the shared arbitrary-mask/shared-table growth laws and arbitrary custom sync layout. It was authored/frozen by the relocation owner and is published here once; other packets should reference this copy. Three leaves (180 physical lines) are proof support, plus a 27-line finite driver. The full project import union is 87 modules/28,181 physical lines for `PlacedIndex`, and 114/32,284 for `DynamicCases`; SDK sources are excluded. This is an added typed schedule contract, not a production source reduction or a whole-public-caller cost saving.

All three pinned original growing-SET inputs give 29 actual rows matching the derived schedule. On those existing rows, custom and default rewrites happen to agree. A separate **helper-only** synthetic RELA entry pointing at the original ABI-note address632, under the actual original/planned geometry, distinguishes custom197232 from default632. That entry is not installed into a native ELF and establishes no loader outcome. The earlier zero-valued helper probe did not distinguish either rewrite; its negative evidence is preserved. Initial proof drafts had a reserved-identifier and record-layout parse failure; their failure log is preserved. No native or production build was started.

## Replay

Use the same Lean4.29.1 SDK and source-pinned 6e parent import roots as the growing-command model. Supply the original files matching `replay-result.json`:

```sh
python3 replay.py --sdk "$SDK" --parent "$PINNED_LEAN_PATH" --work "$NEW_WORK" \
  --input "$ORIGINAL_0" --input "$ORIGINAL_1" --input "$ORIGINAL_2"
```

All four fresh source compiles reproduced their original `.olean` SHA256 exactly; `leanchecker PlacedIndex` returned0. The final laws use only propext and Quot.sound. `receipt.json` binds every actual direct imported artifact and source SHA; `cost-graph.json.gz` records the source-bound project closure. This is an independent research-leaf replay against inherited production artifacts, not a cold production build.
