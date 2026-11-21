# Ordered stored-string prepends in the foreign SONAME command

Candidate `43c0a6a1281e253227359e1b12b4da588d45c19e` changes one production file on `42bfde9a0ee214e415107ce7b4c00a8011b51130`. The grouped foreign command now uses the same operation for adding an absent path and prepending one NEEDED. It reads the source and candidate ordered string rows for each role. A stored edit must prepend the requested tag and visible bytes while preserving that role's remaining rows in order. A failed storage attempt can delegate to the original command-specific writer. A failed view, final read or role comparison propagates the original error. The remaining print, replace, remove, cache and publication steps retain their positions.

An ET_DYN command with `--print-soname` saves one linked DYNAMIC read. A successful stored path saves one class view of the staged source. Both actions still reopen the target. The ADD order is the reverse of the original sorted unique counted operands. The common helper gets their first-NUL spellings, and the fallback gets each entire counted operand.

## Cost

| Closure | 42bf physical / nonblank | 43c physical / nonblank |
|---|---:|---:|
| Flags | 1,306 / 1,228 | 1,298 / 1,219 |
| Main, 144 sources | 33,523 / 30,032 | 33,515 / 30,023 |
| Library, 64 sources | 21,961 / 19,548 | 21,961 / 19,548 |
| Default union, 157 sources | 38,058 / 34,144 | 38,050 / 34,135 |
| All tracked Lean, 160 sources | 36,435 / 32,676 | 36,427 / 32,667 |

The diff adds 27 physical lines and removes 35. The Flags source loses 456 bytes. On the bound direct compiler tier Flags IR decreases from 1,435,576 to 1,420,512 bytes and its public interface from 926,384 to 925,064. The new comparison proof adds 81 research lines, so the combined Main-plus-this-new-proof comparison grows by 73. No older external proof was retired. Runtime performance was not measured.

## Command and proof verification

Both affected sources, Flags and Main, were compiled against the exact 142 retained modules in the 42bf proof compiler lineage. The manifest records all 720 source/interface/IR digests and 337 actual project import bindings. All project sources were compared to Git and the two Cli sources to the 42bf parent manifest. The proof compiler and the predecessor native compiler are separate lineages.

The declaration `same` in module `PrependLaw` proves equality to the previous IO step for every source, tag, byte spelling, eligibility choice, diagnostic and fallback, including both alternatives for rereading the successful original view. `readOnce` permits arbitrary intervening output IO. `additionsInOrder` proves the old IO loop and the ordered fold equal for every list and pure fallible step. The actual production module and the external law were compiled, and the law kernel replayed. The statements cover these operations. Whole-command evidence comes from literal runs.

Each of 21 argument vectors was executed through both interpreted Main versions and the frozen predecessor native (63 executions). All three returned identical status, separate stdout and stderr, total file bytes/digest and ordered linked/runtime rows. Per implementation there were 18 successes and three unchanged 0640 destinations on failure. The fixtures include a little-endian MIPS executable and DSO, a big-endian PPC64 DSO, separately backed DYNAMIC tables, counted operands, early SONAME/NEEDED printing, repeated ADD, removal and both path modes. No candidate native or whole suite was built for this comparison.

- On the split source, the linked table lacks RPATH and the runtime table retains it. Forced SET reaches the stored writer and refuses with `joint SONAME/path role readback differs`. Ordinary SET gets past that test and refuses at the later MIPS linked/mapped comparison. The invalid sh_link fails before either check.
- The real nonempty SONAME/NEEDED print emits `libbar.so\nlibbar.so\nlibc.so.6\n` before the subsequent effects. The original file remains unchanged on all separate-output commands.
- A larger merger with bare ADD fails on the counted operand `libc.so.6\0tail` in the same original executable. Grouped ADD selects the existing spelling at pool 1072, index 162; bare ADD selects pool 2008, index 218. Their linked and runtime name sequences agree exactly, but only the latter stores the complete counted operand. Both outputs have length 71,420. Their SHA-256 digests begin `ae973f54f1c8` and `01fd2d183ead`. The new helper therefore shares the ordered prepend check while leaving the fallback's storage and counted-argument policy intact.

## Reproduce

Run `python3 replay.py REPOSITORY BOUND_42BF_MAIN_PREFIX SDK_4_29_1 [--native FROZEN_42BF_EXECUTABLE]`. The script verifies the supplied baseline, compiles and checks the two candidate modules and the laws, recreates all fixtures from named Git sources, compiles the counted-operand FFI shim from the tracked C source, runs the literal commands and compares the full recorded observations. It removes the temporary directory on exit. The prior native SHA-256 is `26c28a9e1a51f67d73a6482b27a9abeb97f2213ec98e6c8b9d7e3dd3a957052e`. The script requires the exact direct 42bf compiler facets accepted by the recorded source authority at `ad16a8530`; the installed native executable alone cannot supply them. Inputs derive from `471decca` and upstream `2b4b49d3`. The independent ELF reader derives from `2124584cf`. No loader or guest execution was part of this refactoring check.
