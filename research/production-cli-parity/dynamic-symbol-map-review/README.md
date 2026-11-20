# Current dynamic-symbol maps are simultaneous

The older inventory's sequential-map divergence is **refuted** for production `edf21a1`. The actual normal `--rename-dynamic-symbols` caller already resolves every symbol against the original string pool, performs one map lookup, and only then rebuilds lookup indexes and transports ordinal references. No production change is needed for this allegation. [Exact source and native summary](summary.json) · [All observed symbols, hash queries, relocations and loader outcomes](results.json.gz).

## Operation actually consumed by the normal CLI

For each original symbol identity `i`, let `M` be the accepted finite name map. The requested name is `M(originalName(i))` when present, otherwise its original name. It is not repeated substitution until a fixed point. If GNU bucket order induces permutation `π`, the target row at `π(i)` must carry that requested name with the original symbol identity and version association. Relocations must refer to `π(i)`, and every retained hash style must reach the final rows.

`Maps.renameMany` implements this shape: its immutable `ds` provides every old lookup; only the accumulating output pool and output symbol array change during the loop. `finishRenamedSymbols` orders the final GNU symbols and version words. SysV is rebuilt against that final order, then relocation ordinals are remapped. The public map parser rejects duplicate source keys before mutation. This is source inspection plus the finite controls below, not a universal kernel theorem about the complete CLI. [Production source pins](source-pins.json).

The relevant upstream operation is also simultaneous: [pinned renameDynamicSymbols](https://github.com/NixOS/patchelf/blob/2b4b49d36b62690860414dd127f567be4f1f3208/src/patchelf.cc#L2770) resolves each original dynamic-symbol name once, rebuilds GNU order and updates its associated ordinal tables before rebuilding SysV. Its [official test](https://github.com/NixOS/patchelf/blob/2b4b49d36b62690860414dd127f567be4f1f3208/tests/rename-dynamic-symbols.sh) checks names, relocation references and eager native use. The historical dual-hash defect was different: rebuilding SysV *before* a later GNU permutation could leave stale chains even when a GNU-preferring loader worked. Existing production commit `f83f16b` fixed that finalization order; this review does not claim a new fix.

## Independent native controls

Fresh native AArch64 DSOs were built for SysV-only, GNU-only and both hash styles. Both the pinned reference C binary and exact production binary were run through the normal public flag on separate outputs.

| Fixture or request | Distinguishing result |
| --- | --- |
| Chain `north→south`, `south→other` | `south@V_N` still returns37 and `other@V_S` returns91. A sequential map would collapse the first identity into `other`. |
| Swap `north↔south` | The two original values and versions exchange names once. The internal `from_north` relocation still calls the original37-valued function. |
| Alias and merged destination | A real C alias of `north` retains its original value/section/size/version. Mapping both implementations to `common` retains distinct `common@V_N` and `common@V_S`, resolved by native `dlvsym`. |
| Same source spelling, different versions | Two real `.symver` rows named `north` with versions `V_1` and `V_2` become `renamed` once and remain independently callable with values17 and29. |
| Duplicate source key in the map | Both parsers refuse before publication; every destination sentinel survives. |

There are24 successful output cases and six duplicate-key refusals. The independent ELF reader checks every dynamic symbol modulo one substitution, retaining `st_info`, `st_other`, resolved section identity, value, size, version identity and hidden bit. Every relocation referencing DYNSYM retains offset, type, addend and the appropriately renamed symbol identity. Direct SysV bucket/chain traversal and GNU Bloom/bucket/chain traversal separately reach all defined externally visible names, including versioned duplicates. Native `dlvsym` and an internal PLT call then exercise the actual host loader. Source fixture hashes remain unchanged.

These are source-specific tests, not proof of all malformed inputs, all architectures, raw map encodings, all loader versions, other legacy interfaces or complete upstream parity. Duplicate destination names without distinct versions can have ambiguous loader selection; the test uses explicit versions instead of assuming a universal choice.

## Replay

The script creates its C/version sources, maps and outputs in a new directory. It needs a native ELF64 little-endian C compiler, glibc `dlvsym`, Python, and the two explicit executables. No private stage path is embedded in it.

```sh
python3 replay.py --candidate "$LEAN_EXE" --reference "$C_EXE" --out "$NEW_OUTPUT"
```

The exact candidate SHA-256 is `2e9fcef8fa88ff19ebe1cb14837c9167205886af4df7c35ab2d5e977e00a1d8c`. The parameterized final replay passed all30 controls after strengthening the observer to include resolved section and relocation identities. No source patch, new build, duplicated whole suite or production retirement is claimed.
