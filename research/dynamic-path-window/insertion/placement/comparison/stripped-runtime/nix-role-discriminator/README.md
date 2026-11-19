# Nix source-role discriminator

The staged `stale source GOT0` refusal is a **current root-coupling profile restriction**. On both pinned Nix inputs, the elected local `_DYNAMIC` is correct and matches PT_DYNAMIC. The first word of the section named `.got` is zero, belongs to an independent relocation target, and is not even the location selected by DT_PLTGOT. The independent runtime-only Lean reader succeeds.

| Source | PT_DYNAMIC VA / file offset | Local `_DYNAMIC` value | Named `.got` VA / file offset / word | DT_PLTGOT VA / file offset / word |
| --- | --- | --- | --- | --- |
| Pinned Nix executable | 4178368 / 4047296 | 4178368 | 4179008 / 4047936 / 0 | 4180184 / 4049112 / 0 |
| Pinned libnixutil | 2082632 / 1951560 | 2082632 | 2083304 / 1952232 / 0 | 2086968 / 1955896 / 0 |
| Earlier stripped system `true` | 130144 / 64608 | no full SYMTAB election | 130656 / 65120 / 0 | 130656 / 65120 / 0 |

Nix executable input SHA is `099b6b11e5063e0dedf60106a73ce6267634182cbf6b41d888d660c07f4adb1d`; libnixutil is `b936d5248ab7f9fd4fe3fad96e679c05d5900fc6f98f7ac22339ece62b9578bc`. These are the exact installed files fixed in the earlier six-input ledger, not generated replacements. The source-only parser independently checks hashes before and after. No Nix executable, DSO or edited Nix output was executed natively or modified.

## Exact source selections and independent observations

`PathWindowEdit.qualifiedSites` elects the unique full SYMTAB, a unique `_DYNAMIC` text label, requires local binding and ABS-or-selected-section ownership, and checks its value against the selected PT_DYNAMIC address. It then elects the section **named `.got`**, reads its first eight file bytes and requires their numeric value to equal the same root. The independent parser reproduces these exact selections; both files have one SYMTAB and all four preceding equality/owner checks pass. Their selected SHT_DYNAMIC coordinates match PT_DYNAMIC. Source hashes and complete elected values are in [nix-executable.json](nix-executable.json), [libnixutil.json](libnixutil.json) and [source-pins.json](source-pins.json).

Runtime derivation instead starts with program headers and actual DYNAMIC rows, selects tag 3 DT_PLTGOT and maps its complete eight-byte support through one containing file-backed LOAD. It uses no SHT or static-symbol election. On these two inputs, the later section cross-check identifies DT_PLTGOT with `.got.plt`, immediately after `.got`.

The named `.got` first slot is a target in actual DT_RELA data:

- Nix executable: numeric relocation 1027, independently decoded by `readelf` as `R_AARCH64_RELATIVE`, symbol 0, addend 2040408.
- libnixutil: numeric relocation 1025, `R_AARCH64_GLOB_DAT`, symbol 1 `__gmon_start__`, addend 0.

[relocations-readelf.json](relocations-readelf.json) pins the independent tool's matching rows. This identifies real, separately described referents; it is not an implemented relocation-execution model or a proof of loader writes. In particular, this experiment does not change either slot to the DYNAMIC address or assume doing so is harmless.

The actual pinned Lean `RuntimeGOT` reader uses the existing runtimeHeader/readPrograms/readDynamic/mapExtent/scalar interpretation. Its two-file invocation exits 0 with empty stderr: dynamic rows 39/41, the exact PT_DYNAMIC and DT_PLTGOT coordinates above, and word 0 for both. [runtime-lean.json](runtime-lean.json) preserves command/output and driver hash. This is actual runtime-only interpretation of source bytes, not a supplied context or an independent success implication.

The earlier stripped `true` control also has zero GOT file words and ran correctly before/after the harmless private RUNPATH edit (see parent [native-report.json](../native-report.json)). It cannot reach this old guard because full-SYMTAB election fails earlier. The Nix inputs provide the complementary discriminator: **static root election succeeds, while the required first-word equality fails**.

## What is and is not established about admission

The timing owner's optimized staged invocation completes actual `readBoundary` and then reports `stale source GOT0` for each input, before placement. [staged-receipt.json](staged-receipt.json) records that exact source/request/result separately. The whole unchanged UsefulWitnessMain source-reverse build was still running at this receipt cutoff. Earlier 60-second timeouts remain historical timeouts, not retroactively reported completed executions.

This failure is baked into more than a frontend selector: `InsertionContext.observe` calls the same `qualifiedSites`; `CheckedGapInsertion.meaning` calls that observer; the existing Effect requires successful source and target meaning. Therefore **these source bytes cannot simply be claimed to satisfy the old Effect by dropping a preliminary guard**. No old Effect, qualifier, production code or public theorem was changed here.

A useful alternative source interpretation would keep these roles separate: an explicitly observed local `_DYNAMIC` binding, ordinary `.got` cells plus their actual relocation/referent records, and an optional DT_PLTGOT-derived mapped cell whose original value is observed without inventing root equality. Preserve the declared dependency/version/hash results, selected code/watch bytes and protection observations independently. For the in-place trailing removal, the new optional-GOT consumer already provides a narrower actual path/GOT contract; this receipt does not promote it to the old whole Effect or establish applicability of its trailing-path profile to Nix.

For DYNAMIC relocation, the action must follow genuine source-derived references and prove their requested/retained interpretation and protection; changing an arbitrary named `.got` first slot is not a substitute. A separate conservative extension or explicit new observer contract with actual caller migration could address this profile ceiling while leaving the old Effect intact. Preserving all declared package observations would still require its full source-to-success proof and emitted-byte consumers. This is a source-pinned architectural discriminator and bounded recommendation, not that completed migration or an argument to weaken observations.

## Read-only reproduction

```sh
python3 inspect.py --input PINNED_INPUT --sha256 EXPECTED_SHA --out NEW_JSON
```

The script derives runtime roles first, then separately follows the actual static selector and decodes relocation records at the selected named slot. Output must be new. The existing Lean observer can independently replay both files with explicit pinned SDK/mathlib and its coherent source-built imports:

```sh
LEAN_PATH="$RUNTIME_GOT_IMPORTS" "$PINNED_LAKE" env lean -DmaxHeartbeats=200000 \
  --run "$RUNTIME_GOT_MAIN" "$NIX_ELF" "$NIX_UTIL_DSO"
```

Historical exact input paths and invocation are in the reports. No temporary binary is embedded as a portable dependency. The receipt records an existing owner-built Lean reader execution; it claims no additional fresh proof-closure build, Nix output transformation, port-wide admission rate or general ABI equivalence.
