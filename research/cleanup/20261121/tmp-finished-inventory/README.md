# Finished /tmp scratch inventory, 2026-11-21

Inventoried 306 `/tmp/patchelf-*` entries using 227,758,080 allocated bytes. Removed only five loose project-generated input duplicates whose exact bytes remain reachable in pinned Git trees. This removes **360,448 bytes (352 KiB) of last-link file allocation**, 350,806 logical bytes. No source or native build ran.

The receipt names each deleted path, blob, SHA-256 and containing recovery commit. Recover any file with `git show COMMIT:GIT_PATH > NEW_PATH`, using the corresponding receipt fields. No historical data was discarded: the removed files are exact additional copies.

Before deletion, the scoped incoming scan checked symlink lexical and fully resolved destinations, including parent aliases, across 23 active/project/cache/worktree roots: 964 links, zero incoming references. The immediate postcheck again had zero incoming references. Readable process handles and candidate-name command matches had no consumer; inaccessible protected handles remain an explicit limit. No environment content was captured.

New unreleased suite trees appeared during the inventory, so the later snapshot is 305 entries / 965,025,792 allocated bytes. This concurrent growth is not charged to cleanup and is not a global disk-free delta. The largest new trees (552.5 MB one-note-native and 185.1 MB c6-suite at snapshot time) remain held. The historical 116.4 MB MIPS rootfs and 66.5 MB a2ff suite remain held because exact offline recovery/ownership was not established. User document preservation, SDK aliases, quarantine and unique research archives are untouched.

All scan scripts and metadata scratch were removed after this compact record was committed. The retained receipt contains only allowlisted filesystem/provenance metadata; it excludes file contents, raw argv and environment dumps.

## Bounded root-prefix follow-up, 2026-11-22

A separate requested check of the **exact `/tmp/patchelf-root-*` pathname prefix** found 42 pre-existing entries: one directory and 41 loose files. They total **274,695 apparent bytes /413,696 allocated, exclusive regular-file bytes**; ages span November 11–20. This counts unique inode blocks, excludes directory metadata, and does not traverse historical locator targets. There are no large old build trees under this prefix. The largest is `patchelf-root-join-vxxxgkkq`, just 225,280 allocated bytes, containing three historical patches. Twenty-nine loose files are one-line locators into retained project research, not duplicate builds.

No candidate regular file has an exact currently tracked research-file copy by SHA256. The before/after patch pair is byte-identical but retains distinct historical evidence names. After consultation, root directed preserving these originals rather than deleting small evidence merely to lower the pathname count. **No pre-existing file or allocated byte was removed.** Exact metadata, hashes, example naming ledgers and the bounded scan are in `receipt.json` under `rootPrefixFollowup20261122`. The search found 113 plain research files naming one or more exact paths; naming a path alone does not prove its content is archived.

The incoming-hop/process guard checked 1,530 symlinks across known project temporary roots, /dev/shm, three project workspaces and relevant research cache: zero incoming references and zero accessible active consumers. It followed intermediate symlink hops, excluded unrelated temporary/Nix trees, and did not read environment values. **615 process FD directories were inaccessible**, an explicit limit. Only the two metadata files created by this check were removed after incorporation into this existing ledger; no new report directory or build was created.

## November 27 named project scratch

Removed 25,190,400 allocated bytes from `/tmp`. The sources of all 74 files in `lean436-wp` matched their Git blobs in Lean `v4.36.0-rc2`. Eleven loose files matched reachable patchelf blobs. Two linked NOTE fixture directories, four completed experiment directories and ten frozen archives now have verified recovery copies. The copies use 13,508,608 allocated bytes in `~/.cache/patchelf-research/retired-experiments`, a net filesystem saving of 11,681,792 bytes. The receipt in `named-tmp-20261127/receipt.json` maps the loose files to Git blobs and the frozen archives to their members and original digests. `note-fixtures-20261126.tar.zst` contains the two fixture directories. The experiments in `named-tmp-20261127/experiments.tar.zst` include the original links and compiler products.

| Removed from `/tmp` | Allocated bytes | Recovery |
| --- | ---: | --- |
| `lean436-wp` | 991,232 | All 74 relative paths in Lean's `v4.36.0-rc2` tag |
| `elf-note-dependency-G6BKLK3r`, `patchelf-note-extent-ElTv7PMz` | 2,265,088 | `note-fixtures-20261126.tar.zst` |
| `lean-transitive-reuse-ablation-uygt433f`, `rolewise-rows-counter-1ThQu2Yx`, `pool-demand-check-10otd76a`, `patchelf-generic-role-42-l1QddCO8`, the verified primitive checkpoint and 11 Git duplicates | 20,152,320 | `experiments.tar.zst`, `verified.tar.zst` and the `git_duplicates` entries in `receipt.json` |
| Nine frozen archives | 1,781,760 | `source-archives.tar.zst` and the exact input basenames, member names, gzip modes and SHA-256 values in `receipt.json` |

For the [relocation primitive checkpoint](../../../denotation/denotational-redesign/symbol-resolution-design/primitive-extraction/final-checkpoint.json), piping `zstd -dc ~/.cache/patchelf-research/retired-experiments/named-tmp-20261127/verified.tar.zst` into `gzip -n -6 -c` reproduced the original gzip bytes with SHA-256 `f60d6fcd56032ee4ded6b6e994da648c4e3831be90677f89578a33df37bfe1dc`. Nine other frozen archives were checked by reconstructing every original byte from `source-archives.tar.zst`.

The historical audit checkout also retired. Its exact native executable and test scratch have a verified compressed copy. The checkout used 230,920,192 allocated bytes. Its recovery directory measured 36,753,408 bytes on the final recheck, yielding a separate net saving of 194,166,784 bytes. Both original branch names remain available. Unmatched user-document merges, the quarantined control records, prior-art sources with discrepant manifests, and a separate elfutils checkout with uncommitted changes remain in place. [Checkout and native recovery location](../../../README.md#which-branch-contains-which-implementation)
