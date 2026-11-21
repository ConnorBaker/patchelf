# Which version observation still remains after cleanup?

On selected 74a, `MappedPathSet.cleanup` and `PathVersionNeeds.check` have different consumers. The latter compares ordered section and mapped GNU requirements, then calls `importsAt` for each version-enrolled relocation use with its actual symbol and VERSYM halfword. The installed Conda libzstd passes on the exact certified clean bytes with 400 uses in each of ten mapped roles.

Two single-pointer controls preserve the complete `atSource` result and yield successful import reads on both files. The actual `Moved.qualify` returns clean bytes, yet the version check refuses both with `retained relocated import binding changed`.

| Original value of DT_VERSYM | First-role observations |
|---|---|
| 0x10f392 | The selected halfword for symbol 3, memcpy, now overlaps DT_STRTAB. Movement changes that word from 29240 to 104. Three import occurrences differ. |
| 0xf0068 | VERSYM starts at the proposed new backing for .dynstr. All 400 occurrences differ. First use is symbol 203, ZSTD_compressBlock_greedy_row, whose halfword changes from 0 to 27999. |
| Tag replaced by DT_BIND_NOW | The selected collector enrolls zero uses in this profile. Version checking succeeds and normal FORCE writes exactly the certified clean bytes. This file still has relocation rows. |

The ordinary 74a editor refuses the first two requests with `short spelling requires bounded supported consumers`, preserving the destination sentinel. This is the final dispatch diagnostic. The separate version-check diagnostic was observed on the actual emitted clean bytes. The altered VERSYM records are deliberate read-alias controls with no claim about successful system loading.

The historical `CacheVersions.Readings.check` gives the desired check when both component readings agree. Its `certifyWords` acquisition demands equal linked `NeedRoot` records, including their linked pool's file span. Real movement from 0x7238 to 0xf0068 violates that condition. Its per-use `role_frame` seam is narrower and reusable. Each version-selected ordinal requires the elected original and final symbol-cell and two-byte VERSYM read, matching symbol names, usage order and applicable local definition indices. A final symbolic file from `Moved.Result.file` can supply the corresponding final windows from original resources. Blindly reusing the before/after physical origin, or accepting the version-name protection list alone, misses both inequalities above.

Reproduce by running `inputs.py ORIGINAL NEW_DIR`, then the adjacent moved-cleanup packet's bound `CheckMoved.lean IN RAW CLEAN` for each control. Run this directory's `Post.lean IN CLEAN` against the selected product. For the separate ordinary comparison use `--force-rpath --set-rpath '$ORIGIN/../lib' --output DEST IN` and initialize DEST with `SENTINEL\n`. [Generator](inputs.py) · [Actual observations](Post.lean) · [Digests and diagnostics](results.json)
