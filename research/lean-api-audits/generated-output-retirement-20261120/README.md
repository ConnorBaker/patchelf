# Research generated-output retirement, 2026-11-20

Removed only untracked, completed Lean `.olean` output and its untracked internal `.olean` links from the primary research checkout. No directory, source, compiler record, log, ELF fixture, native executable or tracked file was removed. Coordination with registry and sysv found no overlapping ownership. Fresh `/proc` command/environment/maps/open-file checks (including LEAN_PATH), plus incoming symlinks from primary checkout, `/dev/shm`, matching `/tmp` experiment roots and recovery cache, found no active borrower or external inbound target before unlink.

76,125 compiled regular files and 4,097 internal generated links were removed. Every compiled file's exact SHA matched a compile-exit-zero record with its command and a preserved original source SHA. The 1,020 distinct imported artifact hashes named in these records all existed in the original research inventory. The 1,228 unique deleted artifact contents, their matching records, and all 8,673 unique research Lean sources were additionally compressed once and independently streamed/hashed before deletion. No historical artifact regeneration or new proof compilation is claimed. Both recorded compiler executables are the identifiable Lean 4.36.0-rc2 setup; their hashes are recorded.

Measured checkout allocation fell from 38,908,628,992 to 4,879,429,632 bytes. After charging 214,114,304 bytes for the recovery archive and this audit, net reduction is **33,815,085,056 bytes** (about 31.49 GiB). The sum of path allocations differs from actual `du` due to shared inodes; the net uses measured directory allocation. Whole directories removed: zero.

The 3,186 unclassified compiled artifacts (1,926,627,328 summed path-allocation bytes) remain because they lack the exact compiler/source binding required above. All other unique or unclassified research material remains. See holds.json. Largest duplicates include 545 byte-identical Format.olean copies consuming over a billion summed allocation bytes; see largest-duplicates.json.

The final tracked-file postcheck detected three concurrent root-owned documentation edits and stopped finalization. Subsequent reconciliation matched every changed before/after digest to actual Git blobs; all after versions match root commit 379b0be78. Nothing was reverted. Other initial tracked file hashes were unchanged. The receipt records this interruption explicitly.

## Recovery and audit

Recovery directory: `~/.cache/patchelf-research/retired-experiments/research-generated-20261120/`.

`exact-generated-and-source.tar.zst` is 201,588,263 bytes, SHA256 `b4050fa09c4b778da51fbf66539d89d48aa8ff187f6459364b9931614fb0a3ef`. It contains 11,129 hashed members plus manifest.json. Artifact paths are `artifacts/SHA256.olean`, sources `sources/SHA256.lean`, records `records/SHA256.json`. Recover a single exact artifact to an explicitly chosen destination with:

```
zstd -dc "$ARCHIVE" | tar -xOf - "artifacts/$SHA256.olean" > "$DESTINATION"
sha256sum "$DESTINATION"
```

`artifacts.json.gz` preserves every original artifact path, digest, source/compile evidence and eligibility. All eligible entries were deleted; there were no additional live holds. `audit.json.gz` preserves original inventory and incoming links; `tracked-before.json.gz` the original tracked-file digests. The redundant deletion-plan copy was removed after completion, with its hash retained. `removed-links.json.gz` names retired internal links. The compact Git receipt references these cache objects by hash; it does not duplicate compiled output in Git.

The Python files are the actual read-only audit, exact archive builder/verifier and retirement implementation, retained for review. Do not rerun retirement on the already-retired paths. Its original postcheck exception and subsequent reconciliation are documented in retirement.json.
