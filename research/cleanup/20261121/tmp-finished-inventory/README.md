# Finished /tmp scratch inventory, 2026-11-21

Inventoried 306 `/tmp/patchelf-*` entries using 227,758,080 allocated bytes. Removed only five loose project-generated input duplicates whose exact bytes remain reachable in pinned Git trees. This removes **360,448 bytes (352 KiB) of last-link file allocation**, 350,806 logical bytes. No source or native build ran.

The receipt names each deleted path, blob, SHA-256 and containing recovery commit. Recover any file with `git show COMMIT:GIT_PATH > NEW_PATH`, using the corresponding receipt fields. No historical data was discarded: the removed files are exact additional copies.

Before deletion, the scoped incoming scan checked symlink lexical and fully resolved destinations, including parent aliases, across 23 active/project/cache/worktree roots: 964 links, zero incoming references. The immediate postcheck again had zero incoming references. Readable process handles and candidate-name command matches had no consumer; inaccessible protected handles remain an explicit limit. No environment content was captured.

New unreleased suite trees appeared during the inventory, so the later snapshot is 305 entries / 965,025,792 allocated bytes. This concurrent growth is not charged to cleanup and is not a global disk-free delta. The largest new trees (552.5 MB one-note-native and 185.1 MB c6-suite at snapshot time) remain held. The historical 116.4 MB MIPS rootfs and 66.5 MB a2ff suite remain held because exact offline recovery/ownership was not established. User document preservation, SDK aliases, quarantine and unique research archives are untouched.

All scan scripts and metadata scratch were removed after this compact record was committed. The retained receipt contains only allowlisted filesystem/provenance metadata; it excludes file contents, raw argv and environment dumps.
