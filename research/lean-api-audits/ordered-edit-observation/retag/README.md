# Source-qualified forced retag of the elected RUNPATH

The ELF64 ordinary SET dispatcher already has an occurrence-preserving writer. With multiple paths, `flagPathResult` calls `replaceMultiplePathsBytes`. Its `ShrinkPath.occurrences` election finds the last RUNPATH. On the proven source profile the writer changes that row’s tag to RPATH and preserves its index. Updating the two Options of the typed `DynamicSection` cannot identify this ordinal.

[Retag.lean](Retag.lean) proves `OrderedRetag.forced` using the existing ordinary stage. Source conditions include the source pool/section and occurrence reads, the selected RUNPATH’s exact counted spelling, absence of VERDEF and cache preemption, and file-backed live rows through the source terminator. An absent VERNEED, an unavailable exclusive slot, or an eligible plain slot already containing the exact bytes and NUL suffices. The plain-slot case reuses the existing scrub/copy support theorem. The full active row result changes by ordinal, so a second occurrence with the very same index survives. The theorem rereads `Decode.decodeDynamic` through its real first-NULL stopping condition. It assumes the state and extent supplied to the stage; its concluding occurrence projection does not establish fresh header selection or final publication. The tests independently parse both entire files and invoke the ordinary command.

| Original | Qualifier and publication |
|---|---|
| Upstream AMD64 executable modified to have two distinct RUNPATHs | Exact spelling qualifies through the ordinary exclusive slot. The VM stage, ordinary flag command and pinned C++ all give identical bytes. The earlier RUNPATH becomes the print choice. |
| Second RUNPATH reuses the first index, or an inactive suffix references the selected spelling | Both source controls qualify. The first tests ordinal selection on equal rows, the second exercises physical sharing after the active stop. |
| Both host three-provider packages from `alias_sequence.make_package(root, True)` | With the exact request `--force-rpath --set-rpath old`, both pass the source conditions and fresh registered-role check. The whole-file command agrees byte-for-byte with C++. The process changes from exit 11 via `old/libdemo.so` to exit 22 via `libdemo.so/libdemo.so`. The three fresh path rows are RUNPATH libdemo.so, RPATH old, RPATH old. |

[Recorded results](results.json) distinguish the three AMD64 inputs with no registered ClassView role from the two AArch64 packages. Every run independently opens the ELF64 SHT_DYNAMIC and linked string pool. The earlier [same-spelling source/public proof](../../../production-cli-parity/path-version-needs/fitting-source-choice/mode-source/public/same-text/README.md) certifies a different version-slot route. Its singleton semantics and pointwise retag cannot distinguish two equal RUNPATH rows at different ordinals. This result changes no product lines.

## Verification

Lean 4.29.1 strict compilation and independent kernel checking passed on `912e9c71f720acba80fd6ded84fa51b76ca7d18b`. The theorem adds 138 physical research lines and imports 28 physical lines of the existing active decoder proof, with its import adapter, and the existing 135-line RewriteRange module. Compile with a prebuilt product prefix. The host package generators require a native ELF64 little-endian toolchain, glibc and GNU ld. Their generated hashes are environment-specific.

```sh
out=$(mktemp -d "$PWD/.verify-XXXXXXXX")
trap 'rm -rf "$out"' EXIT
# SDK, LEAN_PATH (912 product prefix) and REFERENCE_PATCHELF are absolute paths.
./build.sh "$out"
LEAN_PATH="$out:$LEAN_PATH" python3 replay.py "$out" "$REFERENCE_PATCHELF"
```
