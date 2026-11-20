# Adoption audit: selected dc6, published 5bc, authenticated 2e

Source/tree audit, 2026-11-20. No compiler, native build, suite or loader replay was run. Authentication of the executable remains its existing binding receipt; this audit checks Git content and executable/proof callers.

**No source integration is needed.** `dc6fa644` is not an ancestor of `2e1ce7d0`, but published `5bcfa3e0` is. Their complete `lean/` trees are identical: `47d42ffaa84470ce1d8d6ccb05f213ed326fae1f`. The selected change was adopted on the production history as `b894add4` (shared byte-window proofs), then `5bcfa3e0` (core array search). The combined `94db2f4f..5bcfa3e0` Lean diff is exactly the `dc6fa644^..dc6fa644` diff: 93 insertions, 293 deletions in three files. The selected and current merge base is `925971cfb43d89bd8f1513459ad4833c4fa40c91`.

## Actual retained callers and proof changes

| Selected change | Actual current source and caller | Classification |
| --- | --- | --- |
| Replace custom recursive first-index search | [ElfFile](../../../lean/Patchelf/Elf/ElfFile.lean):175 calls `Array.findIdx?`; `findUniqueTypeIdx`:186 feeds DYNAMIC/DYNSYM/hash/version selectors:212–217 | Adopted; the private `.go` helper is intentionally retired |
| Replace custom search inductions with core laws | [SectionOps](../../../lean/Patchelf/Elf/SectionOps.lean):57,80 consumes `Array.findIdx?_eq_some_iff_getElem` and map congruence; complete file blob equals dc6 | Adopted with public theorem signatures preserved |
| Share ordered encoder byte-window proof | [ByteRoundtrip](../../../lean/Patchelf/Elf/ByteRoundtrip.lean):109,116,130 contains `encode_normalized_size`, `extract_eq_of_readU8`, `readU8_encode_before_sections`; actual header/PHT/SHT readback:176,498,679 and extraction:217,537,711 use them | Adopted; duplicated proof bodies retired, roundtrip endpoints retained |
| Consume the search in ordinary encoding | [Encoder](../../../lean/Patchelf/Elf/Encoder.lean):100 selects `dynamicIdx`, updates that section and proves its selector retained; [Adapter](../../../lean/Patchelf/Elf/Adapter.lean):794,811–829 consumes `updateSectionContent` | Runtime dependency still present; no disconnected replacement |
| Retain public roundtrip proof imports | `Patchelf.lean`:37–38 imports ByteRoundtrip/SectionOps; `OpAdapterPreservation.lean`:31 imports ByteRoundtrip | Proof remains in the public source graph; suite success alone is not the evidence |

Compared with dc6, ByteRoundtrip has only four proof-body adaptations (`unfold parse parseImage`, two `rw [hSecs]`) for the new owner-aware parser. SectionOps is byte-identical. ElfFile's further changes are separately attributable to `f1442c80` (independently elected dynamic/symbol pools), `dd65dae5` (empty/initial-NUL string tables and zero symbol names), and `05a01d0c` (Option-membership decidability). None restores the retired custom search or discards its public laws. Those changes alter validation applicability intentionally; they are not a proof of full ELF validity.

## Upstream and archive reconciliation

Pinned upstream `2b4b49d36b62690860414dd127f567be4f1f3208` is an actual ancestor. Of all 150 tracked upstream paths, 147 blobs are unchanged in 2e. The only differences are `.gitignore` (Lean build exclusions), `flake.nix` (Lean shell plus Darwin shell selection, preserving Linux glibc/musl defaults), and `flake.lock` (nixpkgs revision). No C++ source, original upstream test, CMake/autotools input or release content was lost. `tests/test-class-needed-foreign.py` is additional. This is parity of upstream source inclusion, **not** a claim that Lean implements every upstream operation.

The apparent research deletion must not be called production retirement: dc6 has 7,026 research files; the published product ancestor 5bc has 1,819; 2e has 1,833. **Every 5bc research blob remains identical in 2e**, with 14 additions. Relative to the separate dc6 evidence history, 5,204 research paths are absent, with additional changed/renamed evidence. The selected archive remains reachable on dc6/current documentation history. Do not replace the current evidence tree by a product-tree checkout, nor merge thousands of historical research files merely to force commit ancestry. Keep selected, published, and later tested source labels distinct in the controlling plan.

No tracked Lean file or test present at dc6 is missing in 2e. All tracked Lean sources (including tests and proof-only files) grow from 107 files / 32,275 physical lines to 122 / 34,967; this is **not** the executable import cone, nor a concision gain. The later mapped path/version/name observation and fitted-write features account for genuine new source; their usefulness and parity remain source-specific. This audit does not promote the 2e comparison over the selected baseline.

Run from any checkout containing these commits:

```sh
python3 research/production-cli-parity/adoption-dc6-2e/replay.py
git diff dc6fa644^ dc6fa644 -- lean
git diff 94db2f4f 5bcfa3e0 -- lean
git diff dc6fa644 2e1ce7d0 -- lean/Patchelf/Elf/ByteRoundtrip.lean
git diff 2b4b49d3 2e1ce7d0 -- src tests CMakeLists.txt configure.ac Makefile.am
```

`results.json` pins the audit's exact refs and source counts. Recommended action: preserve the existing source history, reconcile adoption by the exact Lean tree and explicit production commits, and continue the current source-useful fitted-mode obligation. There is no missing implementation patch to cherry-pick.
