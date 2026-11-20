# NEEDED replacement sharing an i386 implicit relocation addend

This is an actual normal-command control, independently executed with the recorded binaries, not an independent production build or a whole ELF/loader proof. The assembly/linker fixtures run through the i386 guest loader under QEMU. Both dependency aliases resolve to the **same provider inode**; only the selected name changes. The callback returns 35 before replacement. `--replace-needed xx/aaa xx/bbb` uses byte-valued POSIX argv, with ASCII names (no invalid-UTF8 coverage).

| Exact source | Lean 71a / joint 41834d6 | C++ 2b4b49d | Fresh fallback 123153fb |
| --- | --- | --- | --- |
| base-alias: name suffix is the REL addend | refuses allocating ELF32 path | emits; SIGSEGV | emits; 35 |
| base-disjoint: separate addend | same refusal | emits; 35 | emits; 35 |
| spare-alias: target name already stored | emits; 35 | emits; SIGSEGV | same prior bytes; 35 |

The actual class-specific source declarations are ELF32LE/EM_386, SHT_DYNAMIC linked to STRTAB, and SHT_REL linked to DYNSYM. The `R_386_RELATIVE` row has symbol 0. On the alias source, its mapped 4-byte implicit addend is `61 61 61 00` (0x616161), inside `xx/aaa`. The C++ pool relocation fills that old site with `5a5a5a5a`. Its disjoint control preserves the callback. Loader traces show the source opens `xx/aaa` and both C++ target and retained comparator open `xx/bbb`.

The source-pinned cause is [rewriteSections, lines 716–724](https://github.com/NixOS/patchelf/blob/2b4b49d36b62690860414dd127f567be4f1f3208/src/patchelf.cc#L716): old replaced non-NOBITS section bytes are filled with `'Z'`. [replaceNeeded, lines 2000–2057](https://github.com/NixOS/patchelf/blob/2b4b49d36b62690860414dd127f567be4f1f3208/src/patchelf.cc#L2000) extends the replaced dynstr. This is distinct from path-specific X cleanup. The original report records an actual successful official Git transport query returning that exact master revision; it is a time-specific reference, not an indefinite latest-parity claim.

A constructive **diagnostic comparator** restores only the four original REL-site bytes in the actual C++ extended-pool output. It keeps the new dependency and all other emitted bytes and returns 35. It is not a second ELF backend, source-usefulness proof or production fix.

Both command-line orders combining replacement and path insertion on the same spare-alias source refuse without output: `string-pool LOAD has writable or zero-fill extent`. This is a profile limit, not an admitted compound-order counterexample. The source pool must be writable for its real relocation.

The independently replayed successor binary 123153fb (SHA f9fd3da5…) accepts all three single replacements while preserving the actual relocation row, site and addend. For base-alias it moves the pool from file480 to496; the old site484 remains intact. It still refuses the two compound orders. This receipt does not claim a fresh independent build or a general ELF32/RELR theorem. No RELR source was tested.

## Reproduce

Require Python3, readelf, the recorded i686 GNU assembler/linker, i386 guest loader/sysroot, qemu-i386, and explicit Lean/reference binaries. No ELF is run on the host directly. All outputs must be fresh directories; binutils host libraries are applied only to native cross-tool commands.

```sh
python3 make-templates.py --as "$AS" --ld "$LD" --host-libs "$HOST_LIBS" --out "$TEMPLATES"
python3 replay.py --templates "$TEMPLATES" --as "$AS" --ld "$LD" --host-libs "$HOST_LIBS" --qemu "$QEMU" --guest "$GUEST" --lean "$LEAN_PATCHELF" --upstream "$CPP_PATCHELF" --out "$RESULTS"
```

The template generator checks the three exact prior linked hashes. Replay records exact argv bytes, binary hashes, exit codes, class-specific raw fields, source immutability and native outcomes. It pins the reference binary hash and uses the supplied Lean binary. It checks any emitted Lean single-replacement target returns35; compound results are recorded, not presumed successful. Use the matching versions in the receipts (binutils2.42, qemu8.2.2); another linker may fail the exact fixture hash gate.

`original-report.json` is immutable historical evidence. `original-receipts.json.gz` retains the original raw logs/source probes, exact source/binary/tool/loader pins and command-metadata incident: an unsealed initial command-list JSON was overwritten; its surviving original logs were reconstructed into an explicitly labeled successor, never represented as the original serialized list. `portable-smoke.json.gz` independently regenerates the same case bytes and results using the explicit-argument runner. `fresh-fallback-replay.json.gz` records the later exact successor binary separately. `manifest.json` charges all shipped source support and binds every file. No binaries or core dumps are included.
