# Normalize a duplicated Bash search path

From a duplicate of the installed Bash RUNPATH, ordinary SET to `$ORIGIN/../lib` produces two RUNPATH occurrences. Ordinary FORCE of the same text changes only the last tag. The surviving store RUNPATH wins over the package RPATH. Executing Bash 5.3.20 after moving the package resolves both `libdl.so.2` and `libc.so.6` in the store.

A different package operation removes all path occurrences, then installs one forced RPATH. Both upstream and the verified Lean editor produce exactly one local RPATH; Bash resolves both libraries inside the moved package. The pathless intermediate is private and bootable in this environment and resolves the store libraries. Exposing partial results through two edits in place would give different publication semantics.

| Native editor | Ordinary SET size | First normalization | Repeated normalization | Ordinal of normalized RPATH |
|---|---:|---:|---:|---:|
| Upstream `48efde6a` | 1,221,697 | 1,276,041 | 1,341,609 | 0 |
| Lean `31a06eab` | 1,210,528 | 1,210,528 | 1,210,528 | 29 |

The two independent table roots (linked section and loaded PT_DYNAMIC plus VA-selected STRTAB) agree at every stage. The entire nonpath tag order and the three NEEDED names are retained. Lean's first normalization also retains all nonpath numeric values from the corresponding SET. Upstream changes DT_STRTAB and DT_STRSZ; requiring exact active raw nonpath values would exclude that working result. Relative ordering *between* path and nonpath rows differs between front and back insertion.

Both normalized files still contain the old full store search spelling once. The old glibc hash appears twice in the file and twice in its regular-file NAR, including the still-required absolute interpreter. All raw absolute store path keys are unchanged. Normalization gets the intended provider identities; it provides no cleanup guarantee for obsolete bytes. Upstream retains a new raw copy of the local spelling on each normalization (1→2→3). Lean reuses the stored spelling and gives byte-identical output on repetition. A subsequent ordinary FORCE on the already-normalized output is byte-identical with both editors. A single-publication implementation could use identity when *all elected roles* already have the sole requested occurrence and other requested effects are satisfied; the duplicate with the final requested spelling falsifies a last-spelling-only guard.

[Action.lean](Action.lean) proves ordered nonpath retention, the singleton path projection, and idempotence of normalization on the ordered occurrence meaning for both endpoint insertion conventions. This is the nonempty, absent-path arm after deleting path rows. The proof makes no physical allocation or cleanup claim. [replay.py](replay.py) tests actual successful second-step applicability on both native outputs. A general original-file theorem would still need to derive that applicability and final publication for the chosen writer. The two commands here operate only on disposable copies.

Replay with `python3 replay.py` and check the 22-line algebra with Lean 4.29.1, `lean -DwarningAsError=true Action.lean`. The script verifies the exact installed source and archived Lean binary, uses the existing C++ binary, and records complete observations in [results.json](results.json). Neither the Nix store nor the installed source is edited.
