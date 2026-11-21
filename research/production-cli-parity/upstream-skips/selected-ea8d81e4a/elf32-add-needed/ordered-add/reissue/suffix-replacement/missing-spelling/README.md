# Replacing a dependency with a previously unstored spelling

On the twice-ADD i386 executables, changing `libfoo.so` to `foo` requires a new first-NUL spelling. The ordinary trial at `dfc536eb2fb11a1ee9bdd640939af4cf8c193985` reuses the registered ADD allocator and the dependency row editor. It first attempts the previous replacement. On its error the fallback requires a single replacement, an original dependency cursor, no section-clobber prohibition or other dependency addition/removal, and absence of the new name in **each** original roster. It allocates a temporary NEEDED, then removes its name and simultaneously replaces the old dependency through the **original** cursor. The ordinary publication applies its existing original-to-final selector once. A failed fallback propagates the previous diagnostic. The trial changes one product file by +13 physical lines. The earlier `5a99129fe` experiment repeated the terminal selection on the successful fallback.

| Input | Bytes before | Bytes after | Selected ADD layout | SHA-256 of normal result |
|---|---:|---:|---|---|
| Compiled client | 8184 | 8184 | Sparse | `563c24cb327ac282cbaf0407c5f35a153e705660ec34817bbf531338d0953fcf` |
| Stripped client | 3436 | 3768 | Compact | `11e637e4e4bf5858d6849c22c6965c9f23f4bf3f826be8cecc8632e8f4bb7ede` |

The stripped sparse alternative also passes the final observations at 7532 bytes. The earlier stored-index and spelling routes, a four-byte write at the old spelling and path-storage reservation have separate results in `missing.log` and `reserve.log`. Empty, stored suffix, stored whole name and absent-old identity use their earlier routes. The two no-clobber refusals retain the existing destination. The ten paired complete files, exit codes and diagnostics agree with 912e. A genuine input already containing `foo` accepts the separate replacement `libbar.so→foo` and retains both occurrences. An independently elected linked-only `foo` excludes the temporary-name strategy. These distinguish source applicability from a first-index or first-reader heuristic.

## What the source qualification proves

`TemporaryStorage.place src old name q` produces bytes with a dependent `Placement`. The ADD choice consumes the registered original-source `AcceptedAdd.winnerWith`. The new `allocated` observation uses source-projected table cells, assigned pool payload, page origins, and **all bytes through the first NUL** at each requested index to derive the four new dependency rosters. In particular the fixed-address client reads through its runtime string pointer. The other two mapped readers use independently elected program roles. This sufficient profile requires the corresponding names to be covered by the new pool payload.

The second acquisition treats the computed ADD intermediate as its input. It obtains the actual `dependencySlots` schedule, licenses it, and proves that emitting the changed four-byte fields agrees with the full scheduled table writes. The original slot lengths and first NULL establish the compacted row count. The returned proof includes actual ADD and compaction success, four original-to-final ordered dependency lists, the nine-tag ordered action on linked and loaded roles, and equal original/final object payloads and import/startup values. Original and planned independent name rosters must agree with the requested action. The qualifier does not read a future guard or run the publishing command. The temporary name must be absent separately in each original roster. Removing by spelling would otherwise delete an existing occurrence; the algebra is proved in the sibling `temporary-add-action` packet at `3ab8a674f`.

The complete ordinary command and exact files were tested on both originals. Turning this placement theorem into an ordinary file-publication theorem still requires deriving the earlier branch decisions, full mapped version-role comparison, nominal stored-needed interpretation, by-use NOTE and remaining terminal gates on the chosen output. The earlier same-row-count projected reader cannot be applied verbatim after compaction has advanced the first NULL. `FromOriginal` for stored/suffix replacements remains in the separate, fully connected 912e packet. This experiment adds no new native build.

## Independent observations and replay

The ordinary Lean VM writes the files above. In stock i386 guest runs with lazy and immediate binding, the compiled and stripped clients each print `libbar.so foo libc.so.6` through both their fixed link-time pointer and the elected program header. Installed, withdrawn, wrong-basename and missing-prior-library conditions for source/output are recorded in `guests.json` (32 runs). The upstream C++ edits also load; on these two inputs their program-header names agree, while the fixed-address client prints three other strings. These are finite guest observations.

Run from this directory with paths to the pinned Lean 4.29.1 binary directory, repository and source/facet prefix from `3f1a9cb6b`:

```sh
python3 replay.py --repo "$REPO" --sdk "$SDK_BIN" --lower "$PUBLIC_912" --public-parent "$PUBLIC_912" --guestkit "$I386_GUESTKIT"
```

Without `--guestkit` the VM/files and proofs still run. Without `--public-parent` only the product trials and file comparisons run. The patch reconstructs the trial against the verified 912e Flags source. `partial-source.tar.gz` supplies seven strict proof leaves and the two manifests bind all actual sources, imported oleans and available compiler facets for the placement cone. The target placement cone is 217 modules, 38,700 physical lines and 466 distinct project imports (667 recorded facets). It includes no full command theorem. `AddRetained` and `Winner` consume the updated original pool capture already used by the actual replacement proof rather than importing competing versions of the same declarations.
