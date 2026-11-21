# Completed parity-audit retirement

The released `/tmp/patchelf-current-parity-audit-5xkr7e_3` source/proof/compiler experiment is retired. Its public MIPS proof is durable through research `01cff6353` and selected production `5f201abfd`. Five canonical source/catalog files were compared byte-for-byte with that research commit; no ancestry claim is made for earlier `fffada54e`.

All reader loans were released. A fresh process fd/cwd check found no active readers, and a scoped symlink scan of 21 project roots (13,686 directories) found no incoming links. The owned latest pointer was removed. This is not an exhaustive scan of arbitrary scripts across all `/tmp`.

The full 2,520-file stage was hashed before retirement. Every noncompiler/evidence file (617 paths) is retained in 345 deduplicated, verified blobs. Compiler facets and generated Git index files are recorded by hash but omitted from recovery. No externally hardlinked inode was counted as released.

Recovery archive: `~/.cache/patchelf-research/retired-experiments/parity-audit-20261121/unique-source-evidence.tar.gz`, SHA256 `37be5797c67b71f79ba2fa2b1dcabd811de678942144b2d916c6edc039f724b3`, 1,694,394 bytes. Verify the digest, read its `manifest.json`, and restore each entry categorized for preservation from `blobs/<sha256>` to its original relative pathname, retaining the recorded mode. `manifest.json.gz` here is the same full inventory; the cache envelope also retains the exact preparation/retirement scripts. No duplicate compiler tier or large archive was created.

Released inode blocks: 381,911,040 bytes from the stage, 15,114,240 bytes from 27 derivative Lean compiler products in prior-art, and 4,096 bytes from the pointer: **397,029,376 bytes gross**. The complete new permanent recovery envelope uses 1,855,488 bytes, yielding **395,173,888 bytes net**, before small Git receipt/object/ref metadata. These are scoped allocated-block figures, not a global filesystem free-space claim.

The original `/tmp/patchelf-format-research` remains unchanged (1,604 KiB): downloaded papers, publication snippets and authored audit scripts lack a fully reconciled original-source retirement record. `/tmp/patchelf-prior-art-qKoYMCcy` retains all source, scripts, logs and baseline (696 KiB after deleting compiler products). Its actual baseline SHA256 is `d394b9bdb2fcdc6b06ccd88683061a3f4ed0baab8cc831c1d0ae61b2b35e1743`, 372,151 bytes; `reduction-verified.json` claims `25914bb89352da9e20053672bf10930368b0478f6a4599d56d2f9baad72fa3d0`, 375,122 bytes. This unresolved discrepancy prevents retiring those originals. Previously archived third-party repositories and all SDK paths/aliases were untouched.

Preparation retained one failed verification attempt: JSON-decoded directory lists were initially compared with Python tuples. It was corrected, the entire archive and source hashes were rechecked, and only then did removal run. No data was removed during that failed preparation.
