# Normal native verification of b192f052

One clean normal default Lake build of frozen product `b192f052daf7fb4f48d6b426c7db8ba6e4670dbc` completed all 310 jobs. No individual component native was built and no production ref was advanced. The predecessor executable is the selected 42bf native, whose production sources also equal selected 0e78e045. Pinned SDK: Lean 4.29.1 Linux AArch64; Cli: 7802da01beb530bf051ab657443f9cd9bc3e1a29.

Native SHA256: `3586be500259750d138cb65fc06783f3bcfd2aac0388629ddbc30025d39acd9d` (161,395,352 bytes). The verified archive is `~/.cache/patchelf-research/verified-native/3586be500259750d138cb65fc06783f3bcfd2aac0388629ddbc30025d39acd9d/patchelf.zst`; its compressed SHA256 is `37df3ac6920796431954a681e6c4cf3d2dc3fdf07a9d16214e9a800acca5ad7b`. `native.json` records both hashes.

## Completed checks

| Check | Completed result |
| --- | --- |
| Official upstream 74 | 65 pass, 0 fail, 9 actual skips |
| Complete local 84 | 83 pass, 0 fail, 1 actual skip |
| All prior 157 named outcomes | classifications unchanged |
| Properties, seed 20261119 | 25 pass, 0 fail, 6 skip; 31 attempts |
| New normal case70 | 20 edits, compiled/stripped, five requests, fresh/existing destinations |
| Independent ADD matrix | 25 candidate outputs equal frozen source-derived expected bytes; 25 predecessor refusals preserve sentinel and mode; two already-present-libc commands succeed |
| Stock i386 guest ADD matrix | all 168 expectations pass, lazy/eager, original/edited, initial/moved package, installed/withdrawn providers |

The 158 named outcomes comprise the official 74 and local 84. Case70 is included in those totals. Its independent observer reads both the emitted header-selected DYNAMIC and the compiled client's fixed original DYNAMIC address. New ADD requests cover one library, a pair, reversed order, repeated names and a repeated single name on ordinary, large-page, duplicate, compiled-client and stripped-client originals. The previous native refuses these 25 requests with `missing spare dynamic row`; the candidate's complete files match the previously frozen VM/source expectations. These are finite denotational byte comparisons, separately corroborated by actual normal native commands and stock loader executions; they do not assert universal refinement.

The guest matrix includes source and edited compiled/stripped clients at their original and moved locations. Withdrawing direct or transitive dependencies gives exit127; installed packages execute and print the expected DYNAMIC observations. `libfoo.so` itself needs `libbar.so` and libc: an initial harness expectation overlooked that edge. Fresh readelf evidence corrected the expectation and all 168 guest calls were rerun. A missing NODEFLIB fixture directory was also repaired before rerunning all 20 corresponding records. Both harness failures remain in `failures.json` and logs; neither changed product source.

Earlier retained/provider coverage was rerun on the same executable: historical 20 mixed commands, 36 mixed commands with 15 companion groups, 56 version-retention/high-bit/duplicate-slot commands, 79 provider controls per editor, standalone and terminal-cache controls, FILTER guests, moved/withdrawn package guests, and 20 MIPS/PPC LE/BE NODEFLIB/debug records. Their complete bytes, diagnostics and preserved destinations agree with the selected predecessor wherever previously successful; stored VM expectations are checked separately. Deliberately unresolved dynbusy originals have no successful guest claim. Detailed commands and results are in the compressed JSON receipts and logs archive.

## Exact source and compiler binding

`bindings.json.gz` authenticates 276 Git source/config files, 158 setup records, 469 imported facets and 146 native link inputs. `typed-deps.json.gz` records actual compiler dependency queries: 158 selected modules and 424 direct selected edges. Setup imports additionally record 3,154 module assignments and 9,463 facet occurrences. All recorded private/server/IR facets are hashed.

| Source closure | Modules | Physical lines | Nonblank lines |
| --- | ---: | ---: | ---: |
| Main | 145 | 33,844 | 30,317 |
| Library | 64 | 21,758 | 19,343 |
| Main union library | 158 | 38,379 | 34,429 |

Against the predecessor, the library loses 203 proof-only physical lines. Main and the full union gain 321 physical lines: ADD contributes 524 and the layout proof reduction removes 203. LayoutEngine's emitted IR and object are byte-identical. Of 145 old linked objects, 140 remain identical, five change, and OrderedAdd adds one. Changed linked objects and imported IR are Flags, ClassNeeded, SourceInsertion.MappedPath, ProjectedDynamic and StageModel. The receipt counts 156 imported IR facets; unimported root IR is excluded while the native-linked Main object is included. `comparison.json` lists exact changed and unchanged memberships rather than inferring compatibility from source counts.

## Portable replay

Use `python3 replay.py --repo RESEARCH_GIT --stage EMPTY_NEW_PATH --sdk SDK_ROOT --cli PINNED_CLI_CHECKOUT`. Default replay restores the two digest-verified native archives and reruns checks without a native build. Add `--build` only when deliberately requesting a fresh normal default build; it binds the archived Git sources and actual imported/link artifacts. This report itself used exactly one build.

Replay requires the existing authenticated recovery catalog at `~/.cache/patchelf-research/retired-experiments/suite-native-parents-20261120`, its saved reference executable (SHA48efde6a...), the two verified native archives, and the pinned research Git objects. Stock qemu, loader and libc are recovered by catalog hashes, not taken from a mutable system install. ADD originals and provider DSOs are included in `add-inputs.tar.gz`; historic source pins are in `pins.json`. The script refuses occupied fixed fixture roots `/tmp/patchelf-c6-suite-yIs0vx3G` and `/tmp/patchelf-production-suite-mo5suxcq`, whose original paths occur in debug fixtures. It leaves its owned stage and those roots for review and audited cleanup. Historical sources and logs retain their original provenance.

`files.json` hashes every packet file except itself. Build, fixture, command and guest logs are in `logs.tar.gz`. Working artifacts were retired after root and all collaborator releases. `review.json` records independent checks and the exact 215-file harness source audit. `cleanup.json` records zero incoming symlinks or process references before and after retirement: 6,035 regular files, 20 symlinks and 916,631,552 last-link allocated bytes reclaimed. The verified native archive and sealed Git receipts remain; the stage pointer was removed.
