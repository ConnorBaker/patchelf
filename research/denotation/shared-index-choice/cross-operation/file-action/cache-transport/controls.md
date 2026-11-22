# Which object survives cache removal?

The GNU AArch64 package contains two local one-byte objects. In the original static symbol table, row 47 names `__do_global_dtors_aux_fini_array_entry` and reads the RUNPATH index. Row 50 names `__frame_dummy_init_array_entry` and reads the first NEEDED index. Both originally read 200. The replacement requests different names from the linked and runtime pools, with both pools offering codes 224 and 456. Only 456 preserves the original low byte 200 at row 50. [Fixture and native cache generation](../cache-control.md)

The pinned native editor creates the resolution cache as section 28. A second input places the same note at section 2. Removing it changes the symbol table ordinal from 25 to 24 and the defining `.dynamic` ordinal from 20 to 19 in the second layout. The symbol ordinals within the table remain 47 and 50. The harness reopens the table and its string table in each file, checks the actual object names, and resolves both symbol values through their defining sections. Independently, the Lean product reader checks the same values under all ten Linux/glibc activation and page-size combinations. A new loader process opens each observed executable with the explicit package library directory and returns 11. [Control runner](controls.py)

## Failure during cache preparation

The adverse sibling changes just row 47's section index and address to the real cache note's byte 12 at VA 196620. Its source occurrence reads the letter `N` (78), both via the section and via its LOAD. Calling the actual `ResolutionCache.prepareEdit` leaves the original NEEDED and RUNPATH strings and index 200 intact. It clears physical byte 131084, removes the note and its LOAD, and gives row 47 `SHN_UNDEF`. Re-electing the enrolled defined object now fails although the row's name and numeric address survive. The guest still returns 11. This disappearance occurs before either replacement code is written.

Both directory orders gave the following public results; the numbers are the final NEEDED indices. The early and late cache removals produce different complete byte strings because their section directories differ.

| Original enrollment | Ordinary cache-bearing fixture | Cache-owned row 47 |
|---|---:|---:|
| None | 224 | 224 |
| 47 only | 224 | Refused |
| 50 only | 456 | 456 |
| 47 and 50 | 456 | Refused |
| 999 (missing on original) | Refused | Refused |

The public API reports `missing enrolled symbol occurrence` for both a nonexistent enrollment and an enrolled row lost during preparation. The independent stage probe distinguishes these causes. Requesting replacement of a dependency absent from both pools preserves the complete cache-bearing file, including the note-owned row 47, on both layouts. This identity never needs a de-cached middle. The actual files and diagnostic lines are recorded in [the replay log](controls.log).

The original cache-bearing package, the prepared bytes and each successful command output are read separately. Source digests are checked after every invocation. Refusals preserve the preexisting destination's bytes, permissions and nanosecond modification time. The ordinary command uses the archived native result as its byte-for-byte oracle. For a positive registered replacement the script also checks the exact replacement code, both complete active name rosters and the section/mapped values.

Replay from this directory with the source-bound cache-transport trial selected in `LEAN_PATH` and the pinned 4.29.1 SDK. The script uses the parent fixture, native archive and AArch64 loader installed on the research host. Its temporary directory is removed on exit.

```sh
python3 -B controls.py "$SDK_BIN/lean"
```
