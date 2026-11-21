# Source-qualified forced retag of the elected RUNPATH

The ELF64 ordinary SET dispatcher already has an occurrence-preserving writer. With multiple paths, `flagPathResult` calls `replaceMultiplePathsBytes`. Its `ShrinkPath.occurrences` election finds the last RUNPATH. On the proven source profile the writer changes that row’s tag to RPATH and preserves its index. Updating the two Options of the typed `DynamicSection` cannot identify this ordinal.

[Retag.lean](Retag.lean) proves `OrderedRetag.forced` using the existing ordinary stage. Source conditions include the source pool/section and occurrence reads, the selected RUNPATH’s exact counted spelling, absence of VERDEF and cache preemption, and file-backed live rows through the source terminator. An absent VERNEED, an unavailable exclusive slot, or an eligible plain slot already containing the exact bytes and NUL suffices. The plain-slot case reuses the existing scrub/copy support theorem. The full active row result changes by ordinal, so a second occurrence with the very same index survives. The theorem rereads `Decode.decodeDynamic` through its real first-NULL stopping condition. Its supplied extent is sufficient for the local stage law. The joint result below binds that extent to the newly parsed image.

[FromFile.lean](FromFile.lean) proves the stronger `fromOriginal` result. The left side actually calls `parse` on the input, builds the ordinary initial state, and calls `flagPathResult`. Starting at the emitted bytes, `parseImage` reads the ELF header and section table again. The theorem proves success, the elected first SHT_DYNAMIC index and all its decoded rows, the elected named .dynstr index and all its bytes, and the result of `Run.lastDynString` for **every** tag. Repeated equal rows remain distinguishable by ordinal. The capacity comes from the selected physical section header; the 26 active rows in the versioned cases have 32 declared slots, and the 14 active rows in the host cases have 17.

[Fresh.lean](Fresh.lean) uses `Array.findIdx?_map` on the actual section arrays. The DYNAMIC selector tests section kind. The named pool selector resolves each section’s name in the re-elected shstrtab. Its source profile requires backed header, section-header, shstrtab and .dynstr windows apart from the eight-byte tag write. It does not ask for preservation of every section payload or disjointness of arbitrary program mappings. This is a sufficient permission for the proof. `parseImage` supplies the fresh typed representation; the subsequent validity gate in `parse`, alternate mapped roles, file I/O and process lookup are checked on the fixtures.

| Original | Qualifier and publication |
|---|---|
| Upstream AMD64 executable modified to have two distinct RUNPATHs | Exact spelling qualifies through the ordinary exclusive slot. The VM stage, ordinary flag command and pinned C++ all give identical bytes. The earlier RUNPATH becomes the print choice. |
| Second RUNPATH reuses the first index, or an inactive suffix references the selected spelling | Both source controls qualify. The first tests ordinal selection on equal rows, the second exercises physical sharing after the active stop. |
| Both host three-provider packages from `alias_sequence.make_package(root, True)` | With the exact request `--force-rpath --set-rpath old`, both pass the source conditions and fresh registered-role check. The whole-file command agrees byte-for-byte with C++. The process changes from exit 11 via `old/libdemo.so` to exit 22 via `libdemo.so/libdemo.so`. The three fresh path rows are RUNPATH libdemo.so, RPATH old, RPATH old. |

[Recorded results](results.json) distinguish the three AMD64 inputs with no registered ClassView role from the two AArch64 packages. Every run independently opens the ELF64 SHT_DYNAMIC and linked string pool. The earlier [same-spelling source/public proof](../../../production-cli-parity/path-version-needs/fitting-source-choice/mode-source/public/same-text/README.md) certifies a different version-slot route. Its singleton semantics and pointwise retag cannot distinguish two equal RUNPATH rows at different ordinals. This result changes no product lines.

## Verification

Lean 4.29.1 strict compilation and independent kernel checking passed on `912e9c71f720acba80fd6ded84fa51b76ca7d18b`. Source cost is 138 + 103 + 65 new physical proof lines for the writer, fresh reader and joined statement. The build also reaches 197 physical lines from four extracted or imported older proof modules including adapters. With the original 145-module Flags closure (34,108 physical), the joined theorem reaches 152 modules and 34,611 physical lines; the executable controls are additional. The ordinary product is unchanged. The earlier extent-only packet is b0c519f0a. Compile with a prebuilt product prefix. The host package generators require a native ELF64 little-endian toolchain, glibc and GNU ld. Their generated hashes are environment-specific.

```sh
out=$(mktemp -d "$PWD/.verify-XXXXXXXX")
trap 'rm -rf "$out"' EXIT
# SDK, LEAN_PATH (912 product prefix) and REFERENCE_PATCHELF are absolute paths.
./build.sh "$out"
LEAN_PATH="$out:$LEAN_PATH" python3 replay.py "$out" "$REFERENCE_PATCHELF"
```
