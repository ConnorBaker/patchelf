# Source-derived cleanup of the moved string pool

On the installed Conda `libzstd.so.1.5.7`, the ordinary forced setter grows the spelling `$ORIGIN/` to `$ORIGIN/../lib`. The move first leaves two copies of the old spelling. Starting with the original file and request, `Moved.qualify` derives both assignments made by production `MappedPathSet.cleanup (moved := true)`. The selected 74a206848 normal editor returned the same 1,103,584 bytes. [Full file digests and controls](cases.json)

The old path row selects string index 14774. The original section link elects a pool at 29240. The moved link elects a pool at 983144 whose copied prefix retains the original bytes through their first NUL. The resulting physical starts are 44014 and 997918. Both old eight-byte contents become `XXXXXXXX` and both NULs stay at their original positions. The appended request has its own terminating NUL. The complete raw-to-clean file difference has 16 bytes. A continued byte search for obsolete text is a different observation. The marker control below preserves both old strings although cleanup performs both assignments.

## Actual caller and source permissions

`Moved.Result` exposes successful original parsing and path acquisition, the raw mover equation, fresh raw-stage path acquisition, successful cleanup, and `clean = emit src combinedWords`. Each scheduled span reads back its proposed bytes and each protected physical range reads the same in the raw and cleaned stages. At the actual `CLI.moveOrdinaryPool` caller the result proves equality to the remaining interpretation starting at `MappedPathSet.check` on these cleaned bytes. The trailer, final parse, section validation, and emitted cache absence also remain in that continuation. Source cache absence and original typed validity are checked on the original. Standalone cleanup uses no external ranges at this caller. The six normal processes additionally exercise all later gates on these particular files. [Caller and result](MovedCaller.lean)

The nonempty source domain is obtained by the following computations.

1. The parent’s original supported role acquisition and two licensed schedules imply success of the raw pool move. A single context exposes the modeled view, copied-pool wire equality and fresh raw-stage roles. It uses the original bytes and sparse assignments, including the whole-copy shortcut. It does not require an observed target file.
2. The cleanup table plan reads section, program, symbol and header resources. Each linked or mapped pool elects its physical location separately. Original path rows provide the old strings and locations. Corresponding new pools enroll a second location only for a byte-equal copy through the first NUL. The sparse source windows establish which old strings are present at those locations after the move.
3. The source forecasts derive the actual order and multiplicities of section and runtime GNU version reads and declared and mapped object reads. On the installed original, version demand contributes 13,746 entries and object demand contributes 123. Runtime DYNAMIC rows include their terminator. Each fresh role supplies live strings and symbol spellings. A matching suffix in the elected pool protects its NUL-inclusive span. This spelling comparison can protect an equal name even if its actual reference has another index. [Version resources](../moved-versions/README.md) · [Object resources](../moved-objects/README.md)
4. The real scalar run scan collects contiguous unprotected bytes still matching the enrolled old name and writes the replacement marker. Its input permissions check bounds, agreement among assignments, and agreement with every protected byte at an overlapping write. They inspect the original and sparse assignments. `cleanup_eq` connects the projected scanner to the actual moved branch; `DynamicRows.write_useful` converts the source license into successful production output. [Branch equation](MovedLaw.lean) · [Source schedule](MovedSchedule.lean)

The earlier fitting fixed-point proof uses bounded pools and the non-moved branch. The stored one-emission source frame does not give these two mover stages. The shared sparse byte, wire, typed role and write laws apply to the composed stages.

## Independently elected bytes

The optional `Moved.observe` follows the actual section links, requires a single original linked path, and checks complete source spellings at its old index in both pools. It does not use the occurrence list to select the sites. At every byte through the NUL, `Observed.atBoth` returns the original spelling byte for the terminator or a protected position, and 88 for any other spelling byte. The additional finite permission checks the sparse prior value and the effective value of the scrub assignment at these two independently located sites. This latter check is the finite desired byte equation expressed on the source schedule. It is separate from the source proof of cleanup success and from any universal scan-coverage theorem. `omittedX` demonstrates why the observation permits an omitted write to a byte that already equals 88. The output equality says nothing about removing every copy of a spelling elsewhere. [Byte-level API and limitation](MovedSites.lean)

| Original control | Old pool bytes changed | Copied pool bytes changed | Observable distinction |
| --- | ---: | ---: | --- |
| Installed original | 8 | 8 | All 14,290 protected ranges license both runs. |
| SONAME points to adjacent `GLIBC_2.17` | 8 | 8 | The adjacent terminator ends immediately before the old path. |
| SONAME selects `IGIN/` at old index +3 | 8 | 3 | The live name shares the copied path’s terminator. |
| Static object owns the five-byte copied suffix | 8 | 3 | Its declared and mapped physical reads protect the suffix. |
| A GNU version auxiliary selects `ORIGIN/` at old index +1 | 8 | 1 | The version-name spans protect the copied suffix. |
| Old spelling equals the marker `XXXXXXXX` | 0 | 0 | Both eight-byte assignments remain, and raw and clean are byte-identical. |

The five modified originals are observer controls derived from the installed file. The comparison covers the named file observations and actual ordinary setter processes. [Normal editor and proof outputs](cases.json)

## Cost and replay

| Endpoint | Modules | Physical lines | Distinct project edges |
| --- | ---: | ---: | ---: |
| Parent ordinary gate through entry to cleanup | 170 | 35,544 | 378 |
| Closed source result through successful cleanup | 178 | 36,046 | 389 |
| Two independently elected site laws | 179 | 36,119 | 390 |
| Actual proof case driver | 180 | 36,135 | 391 |

The closed source result adds 502 transitive physical lines over the earlier gate. The case driver binds 394 project import occurrences and 618 compiler facets. The shipping code and native binary are unchanged. [Exact compiler bindings](bindings.json.gz)

Use the Lean 4.29.1 `bin` directory and the exact installed file with SHA-256 `e7808cb1d5adf241cb251ac0cb0f3b4497f404880aca38338126d740e64d567f`.

```sh
python3 replay.py "$SDK/bin" "$CONDA_PREFIX/lib/libzstd.so.1.5.7" \
  --lower "$EXACT_74_PRODUCT" --editor "$ARCHIVED_74_EDITOR"
```

The bound product path is optional. With it, replay checks every source, recorded facet hash and actual direct import and recompiles the research sources. Without it, replay builds the required product sources from Git with the supplied SDK and checks source identity, direct imports, kernel acceptance and outputs against the same records. That latter mode creates fresh local compiler artifacts. The optional editor accepts the verified executable or its zstd archive. The runner uses temporary output files, verifies every original again, and accepts repeated `--case` selections.
