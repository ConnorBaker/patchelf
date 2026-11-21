# When duplicate paths can stay

A second ordinary FORCE on the installed duplicate Bash after SET to `$ORIGIN/../lib` produces **two RPATHs** with the requested spelling. The moved executable resolves both `libc.so.6` and `libdl.so.2` in its package even with a real competing directory in `LD_LIBRARY_PATH`. A third FORCE returns identical bytes. On this source, a singleton is unnecessary even for that stronger provider preference.

| Moved executable's ordered paths | Clean lookup | With competing directory |
|---|---|---|
| RUNPATH(store), RUNPATH(local), ordinary SET | package | external |
| RUNPATH(store), RPATH(local), first FORCE | store | external |
| RPATH(local), RPATH(local), second FORCE | package | package |
| RPATH(local), normalized singleton | package | package |
| RPATH(store), RPATH(local), controlled order | package | package |
| RPATH(local), RPATH(store), reversed | store | store |
| RPATH(local), RUNPATH(store) | store | external |
| RUNPATH(local), RPATH(store) | package | external |
| No path | store | external |

Each cell applies to both resolved provider files. The competing directory holds separate regular files with the same library contents. Bash’s version is unchanged in all 20 launches. Each launch is paired with a separate glibc loader trace in the same environment; resolution identity is the canonical file path. The unchanged version alone cannot distinguish the picks.

Glibc 2.44 walks through active dynamic entries in file order up to the first NULL, assigning each encountered entry to the corresponding slot. Later occurrences replace earlier ones. The presence of RUNPATH clears the RPATH slot, even when the RUNPATH text is empty. For a direct bare-name dependency of this ordinary executable, glibc tries applicable RPATH directories before `LD_LIBRARY_PATH`, then RUNPATH directories, then available system lookup layers. The source archive used by the installed glibc derivation has SHA256 `37f600f2bef3c5e8300147059568b2a2e40a7ad6ccc65ce942556d49429cc667`. See lines 45–68 and 185–186 of [get-dynamic-info.h](https://github.com/bminor/glibc/blob/glibc-2.44/elf/get-dynamic-info.h), and 2032–2094 of [dl-load.c](https://github.com/bminor/glibc/blob/glibc-2.44/elf/dl-load.c).

[Selected.lean](Selected.lean) uses the existing executable `ShrinkPath.occurrences` with the entire row as its projected value. Keeping tag and text together distinguishes precedence. If that selected pair equals the requested pair in each elected loader role, it yields the same ordered direct search layers for every common expansion, supplied environment list and fallback list. A preserving operation can then leave duplicate rows alone **for that observation**. A clean-only provider guard can also accept the double RUNPATH here, but ceases to ensure package priority when the environment competes. Checking only the physically last row would incorrectly accept the first FORCE. Distinct directory spellings can resolve to the same file, so equal selected pairs are sufficient and may be stronger than necessary. Actual resolution also depends on token expansion, accessibility, contents and loaded state. Secure execution, preload/audit, transitive dependency resolution, explicit row-normalization requests, and raw string cleanup require separate contracts.

[observe.py](observe.py) performs all real edits, changes the four additional control pairs in disposable byte arrays, moves the package and checks the predicted selection against twenty actual Bash commands and twenty loader traces. [Results](results.json) preserve both resolved provider identities by class, the exact row order and SHA of every executable. The basename in each identity class is fixed to the requested library; no symlinks are used. The companion [normalization comparison](../README.md) includes full store and package paths and old raw reference counts. Lean 4.29.1 checks the small interpretation against the verified 912 source. No store writes or native build were needed.
