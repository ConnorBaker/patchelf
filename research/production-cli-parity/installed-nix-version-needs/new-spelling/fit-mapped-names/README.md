# GNU version names in a fitting path slot

A path that fits its old spelling can still change a GNU version requirement. A provider or auxiliary record may reference a byte inside the spelling. For the installed Nix executable and libnixstore, the proposed fitting write preserves the ordered provider and version demands in every tested runtime role. Moving one provider or auxiliary index to the old path's final character reverses that result in all ten roles. Moving an auxiliary index to the preserved terminating NUL keeps its empty name. [Original inputs and changed-index controls](controls/README.md)

## What the proof reads

- `Slot.typed_role` resolves version demands through the string pool returned by the actual 9e `replacePathBytes` operation when `exclusivePath?` selects the supplied fitting slot. It takes its DYNAMIC rows and version records from the original role. Its original-file conditions check the elected slot, the name bytes through their first NUL and the bounds of the records the chain visited. [Typed setter](TypedSlot.lean) · [Typed role theorem](TypedVersions.lean)
- `Slot.role_emit` reads the provider and auxiliary records from the actual result of the byte writer `emit`. The original-file check maps each original 16-byte record and licenses the proposed writes against its contents. The theorem takes a supplied target role whose version-tag rows, layers and pool satisfy explicit equations. [Emitted records](SlotEmit.lean)
- `mapped_demands_emit` also reads the pool from the emitted file through the production `mappedPool` function and rereads the records through `demandRows`. Its input consists of original bytes, the physical fitting slot, mapping layers, supplied rows with their DT_STRTAB, DT_STRSZ and version root, and the source checks for the names and record words. The result is the same ordered list of original provider and requirement values. Its byte writer applies a single physical assignment covering the original spelling and terminator. [Mapped pool and demand-chain theorem](SlotMapped.lean)

The mapped theorem starts at supplied DYNAMIC rows and mapping layers. Independently selecting them from final ELF bytes and connecting that selection to the ordinary command's final writer are separate obligations. The typed setter equation and the singleton byte-writer equation have distinct result types. These proofs cover version-need demands. The full loader's versioned symbol resolution and Nix's store-reference scan are separate observations.

## Source controls

The two original files elect two roles at each of five page sizes. The executable contributes 280 name observations and the library contributes 350. All 20 roles satisfy both the exact name check and the physical record check. On the three one-field controls the record check succeeds throughout. Name agreement fails for both final-character controls and succeeds for the NUL control. [Case counts and hashed rows](controls/expected.json) · [Probe](controls/Probe.lean)

## Verification

Run the proof replay against the compiled product at `9e5495de182db9f7df58538016358a496d88cf9d` with the matching Lean 4.29.1 SDK. The catalogue identifies inherited research sources by Git commit and path, so the local Git object database must contain those commits. The output directory must be fresh.

```sh
python3 verify.py --sdk "$SDK" --product "$PRODUCT_LEAN" --out "$NEW_PROOF"
```

The control replay takes `$NEW_PROOF/build` as its research import directory. [Catalogue](sources.json) · [Verification driver](verify.py) · [Control replay](controls/README.md)

## Checked import cones

| Root | Research modules | Research physical / nonblank lines | Product modules | Product physical / nonblank lines |
| --- | ---: | ---: | ---: | ---: |
| SlotVersion | 10 | 784 / 713 | 45 | 11,816 / 10,475 |
| TypedSlot | 2 | 182 / 161 | 43 | 11,220 / 9,916 |
| TypedVersions | 12 | 867 / 793 | 45 | 11,816 / 10,475 |
| SlotEmit | 11 | 838 / 762 | 45 | 11,816 / 10,475 |
| SlotMapped | 15 | 1,069 / 969 | 45 | 11,816 / 10,475 |

The joint replay checked 17 research modules and bound 45 product modules through 386 compiler-recorded dependency entries. Each research leaf passed Lean with warnings as errors and a 200,000-heartbeat limit, followed by `leanchecker`. The four-leaf extension reused the thirteen checked leaves from the first pass. The counts include shared imports once per root and exclude SDK implementation code and the finite control harness. [Compiler and kernel receipts](bindings.json.gz) · [Machine-readable cost](cost.json)
