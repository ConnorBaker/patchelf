# Original validity counter for cache removal

Authority: actual cache candidate `30b44de0462e3b6fa05070d0019a794a598461de`, source/artifacts `/tmp/patchelf-f8-cache-bearing-C9hwJFWD`, original f8 project imports `/tmp/patchelf-forced-public-f8/lib`, Lean 4.29.1. No production or native build was run.

The current source certificate and original `ParsedElf.isValid` do **not** imply the cache output's `ElfFile.IsValid`. `pool-alias-refs0.so` is an actual executable counter to that implication: its original `parse` succeeds, `sourceReady` succeeds, but `typedModel` fails `strtabsWellFormed`. This is a synthetic nominal metadata overlap, not a claim of ELF ABI or native-loader validity. The original library has been changed only in its nominal dynamic string-table extent, dynamic string-reference indices and dynamic symbol names. The latter indices become zero, which keeps the original typed validity bounds satisfied.

The new nominal STRTAB is the source SHT prefix `[11010048,11012497)`. It begins and ends in NUL. Cache compaction writes SHT row 38 byte 16 at offset 11012496 from 0 to 64, violating its final-NUL invariant. The original removed note is independently owned, so `runtimeOwner` correctly accepts its removal. Its ownership check does not frame this retained SHT alias.

`SourceFrames.lean` is a compiled diagnostic only. It demonstrates that source `Licensed` resources protecting original STRTAB, DYNAMIC and DYNSYM payloads admit BOTH genuine installed cached CLI and DSO and reject the counter. Its actual `emit_read` law derives the emitted byte equalities. Whole DYNSYM preservation is stronger than needed: `IsValid` consumes only `st_name` there; legitimate `st_shndx` updates must be admitted by a final general producer. This guard has not been installed in any caller.

The exact remaining integration obligation is: for each target SHT ordinal `j`, use the original survivor ordinal `i = if j < n then j else j+1` and original source row/copy resources to derive that the actual `sectionImage` row retains original name/type/offset/size. Link/info transport is permitted. Derive each retained STRTAB/DYNAMIC content reading and each DYNSYM name from source `Licensed` slices (equal-value overlaps allowed). This yields original-to-new selected dynamic/dynstr/dynsym and shstrtab readings. Transfer original validity's intrinsic payloads, header counts, first NULL section and type/name uniqueness along the injective ordinal map. Then pass that derived proof to `typedRead` in place of `if hv : e.IsValid`; its existing `parse_image` already supplies actual parse refinement. The original `parse src = .ok pe` proof must also be carried by the actual public caller; arbitrary supplied `pe` is not a raw-source grounding.

An unselected 114-line partial validity-transfer experiment is retained outside this packet and has no acceptance credit. It is not part of the public caller cone. Existing FiniteEdge/Survivors prove index transport, not the missing complete SHT/payload bridge. ShapeUpdate handles same-size single-section content replacement, not deletion. Follow-up work is deriving the original-source replacement; this packet does not claim it.

Replay the actual counter without building a product:

```sh
python3 replay.py --lib ORIGINAL-CACHED-LIB --sdk LEAN-4.29.1-ROOT --cache-imports CACHE-PACKET-IMPORTS --f8-imports F8-IMPORTS --out NEW-SCRATCH
```

The input must be the pinned cached installed DSO. The script records its hash, creates distinct outputs, chooses an originally NUL SHT byte that actual cache compaction changes, applies the three original-only mutations above, and invokes the actual Lean readers/planner. Generation's use of a prior emitted file is only adversarial fixture construction, never a source applicability condition. No environment dump is recorded.

The additional `header-controls.py` replay starts from the same cached DSO and constructs three originals that all pass actual `validateBytes` and cache source preparation. A bounded STRTAB ending at the changed `e_phnum` byte loses its terminal NUL during cache deletion and actual emitted parsing fails. An equal-byte overlap succeeds. A STRTAB whose interior changes but whose boundary NULs remain intact also parses successfully. Thus whole-payload licensing is sufficient protection, not a necessary intrinsic validity condition. Retaining interior spelling observations is a separate obligation. The replay uses the same explicit arguments as `replay.py` and writes generated inputs only under `--out`; it does not run native code.
