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
