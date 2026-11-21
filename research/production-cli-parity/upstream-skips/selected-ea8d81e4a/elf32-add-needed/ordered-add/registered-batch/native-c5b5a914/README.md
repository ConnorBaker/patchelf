# One normal native build of c5b5a914

The frozen combined trial `c5b5a9143c1ee13596fdb48b09936602520f6df8` completed one clean normal default Lake build: all 310 jobs passed. No component native was built separately and no production ref changed. This extends selected b192 by the resident OrderedAdd runtime, the two repeated-edit test/doc files and selection documentation. The exact Git archive, SDK Lean 4.29.1 Linux AArch64 and pinned Cli 7802da01 are bound in the receipt.

Native SHA256: `067601fe6bf08e48011667eed3a5ceebbdb197ee18c867fd518e5008cb175f9d`, 161,429,136 bytes. The verified archive is `~/.cache/patchelf-research/verified-native/067601fe6bf08e48011667eed3a5ceebbdb197ee18c867fd518e5008cb175f9d/patchelf.zst`. Compressed SHA256: `f539366238e71d16dd066c33ffcf67e3c1a3de56bd62f2b4782d533f82aad8be` (39,836,057 bytes). Decompression independently reproduces the native hash. The predecessor native is b192 SHA3586be500259750d138cb65fc06783f3bcfd2aac0388629ddbc30025d39acd9d.

## Completed verification

| Run | Actual result |
| --- | --- |
| Official upstream 74 | 65 pass, zero fail, nine actual skips |
| Complete local 84 | 83 pass, zero fail, one actual skip |
| Prior 158 named outcomes | every classification unchanged |
| Properties | 25 pass, zero fail, six skip, 31 attempts; seed20261119 |
| Expanded normal case70 | 20 original edits and ten reissues pass on compiled and stripped originals |
| One-shot ADD | 25 commands per native: all 50 succeed with identical complete bytes matching the earlier frozen expected outputs; two additional candidate already-libc commands succeed |
| One-shot stock guest | 168 installed/withdrawn, lazy/eager, initial/moved outcomes pass |
| Repeated ADD | 24 complete native files match frozen VM expectations and both independent emitted-byte readers |
| Repeated stock guest | 288 initial/moved, installed/withdrawn, lazy/eager outcomes pass |
| b192 second calls | 12 refusals preserve original sources, missing destinations or existing0640 sentinel bytes and mtime |

All 215 actual harness files under lean/tests and tests match the frozen Git blobs. Case70 is part of the 158 named outcomes, not an additional suite. Its readers independently elect the current PT_DYNAMIC and read the compiled client's fixed original DYNAMIC address. The guest itself prints both enumerations for the compiled and stripped clients. The original 25-request matrix covers ordinary, large, duplicate, compiled and stripped sources; one name, pair, reverse pair and repeated requests retain the established sort-and-distinct behavior within a single request batch.

The repeated matrix uses ordinary, compiled and stripped originals with eight successive alternating single-name ADD commands. At each step it preserves all older dependency occurrences in order; repeated names across separate invocations remain repeated. It checks source immutability, normal existing0640 publication, the current header-selected reader and the fixed original-address reader, complete output hashes and original-source expected outputs. Eight-step file sizes are:

| Source | Sizes after edits1 through8 |
| --- | --- |
| ordinary | 3688,3972,8068,8068,8068,8068,8068,8068 |
| compiled | 4088,8184,8184,8184,8184,8184,8184,8184 |
| stripped | 3116,3436,3776,7872,7872,7872,7872,7872 |

All 24 full files equal the frozen actual VM outputs supplied with the repeat fixtures. The proof owner's separate original-source certificates cover depths2,3 and8 on these three originals; finite native and guest comparisons are distinguished from that theorem. Existing one-shot source certificates and their 15-output subset are not inferred from native success. Runtime execution uses the unchanged stock i386 qemu, loader and libc, with both providers installed or each withdrawn. `libfoo.so` also depends on libbar, so withdrawal expectations include transitive dependencies. All installed cases return the expected names (or Hello World on ordinary); withdrawal gives exit127.

For the predecessor comparison, the same candidate first outputs are also valid b192 first outputs. b192 refuses the next foo or bar request on each of three sources, for both missing and existing destinations: `patchelf: insertion splits existing backing`. The frozen old test only has four compiled/stripped second-call sites; this independent matrix checks twelve cases. Refusal preserves the source and the existing sentinel/mode/mtime, and creates no missing destination.

Prior publication matrices also pass on this executable: mixed path/provider cases, version-slot/high-bit/duplicate controls, retained symbols and auxiliaries, partial/provider names, standalone and cache-normal controls, initial/moved package guests, FILTER world selection and MIPS/PPC LE/BE NODEFLIB/debug cases. Previous successful outputs retain complete selected bytes and diagnostics; refusal sentinels remain intact. The detailed separate receipts retain exact commands and scope. No guest success is claimed for the deliberately unresolved dynbusy original. No universal all-input old/new theorem follows from these finite runs.

## Known cross-operation limit

Repeated ADD passing does not establish safe composition with REMOVE or REPLACE. On the same full and stripped clients, ADDfoo then ADDbar gives both readers `[bar,foo,libc]`. Subsequent REMOVEfoo, REMOVEbar or REPLACEfoo-to-bar publishes the requested current PT_DYNAMIC list while the fixed original list stays stale. The independent cross-operation matrix has six publications and24 lazy/eager moved-package guest executions: they exit zero but print the wrong fixed list. Root independently reproduced four overlapping observations (two clients times REMOVEfoo/REPLACEfoo-to-bar); these are not four additional loader or suite failures. Two SET controls refuse safely. This is a real unresolved retained-observation counterexample on this trial, separate from the passing ADD-only matrices above. See `ab595a729` and the [cross-operation record](../../reissue/README.md#mixing-dependency-operations). No broad whole-editor composition claim is made here.

## Source and compiler identities

The receipt binds 276 Git source/config files, all 158 module setups, 469 imported facets and 146 native link inputs. Actual compiler dependency queries record 158 selected modules and424 direct selected edges. Setup imports record3,154 module assignments and9,463 facet occurrences. All158 setup import maps are unchanged from b192.

Only the OrderedAdd linked object and its imported IR/olean/server facets change:145 other linked objects and466 other imported facets match b192 exactly. Recorded private facets remain identical. Of the276 archived files,271 match; the changed five are OrderedAdd, its Python test helper and test documentation, ARCHITECTURE and STATUS. No dirty working-tree documentation was used: sources came from the immutable Git archive. LayoutEngine and every library source are unchanged.

| Closure | Modules | Physical lines | Nonblank lines |
| --- | ---: | ---: | ---: |
| Main |145|33887|30360|
| Library |64|21758|19343|
| Main union library |158|38422|34472|

Main and the full union grow43 physical lines relative to b192; the library is unchanged. Imported IR counts exclude unimported root IR while native link identities include Main. `comparison.json`, `bindings.json.gz`, `typed-deps.json.gz` and `tests-source.json.gz` give exact memberships and actual artifact hashes.

## Replay and failure records

Run `python3 replay.py --repo RESEARCH_GIT --stage EMPTY_NEW_PATH --sdk SDK_ROOT --cli PINNED_CLI_CHECKOUT`. Default replay restores both verified archived natives; `--build` deliberately requests a new clean normal default build. This report used exactly one build. Native archives and the authenticated suite recovery catalog at `~/.cache/patchelf-research/retired-experiments/suite-native-parents-20261120` supply tools and stock guest bytes. ADD/repeat originals, expected files, provider DSOs and source/VM logs are archived here; no mutable donor is required. The replay refuses occupied original fixture paths `/tmp/patchelf-c6-suite-yIs0vx3G` and `/tmp/patchelf-production-suite-mo5suxcq`, retained because fixture debug data names them. It leaves its owned stage and these fixture roots for review and audited cleanup.

There were three harness incidents, all retained in `failures.json` and logs. The first repeat guest attempt lacked the copied loader's executable mode and placed libc outside the explicit search path; fixture setup was corrected and the complete24+288 run repeated. A historical summary reader ran before the full suite receipt existed; only that dependent suffix was rerun after the suite completed. Finally the historical FILTER guest preflight still required older executable hashes; only those two expected native digests were updated to the verified c5b5/b192 archives before rerunning the unchanged cases and outputs. No product source changed and no second native build occurred.

`checked.json` verifies the cross-receipt assertions. `files.json` hashes all packet members except itself. After root and all collaborator releases, target-resolving symlink and /proc cwd/exe/fd/maps audits found no incoming references before or after retirement. `cleanup.json` records removal of6,173 regular files and20 symlinks, reclaiming764,506,112 last-link allocated bytes. The stage, fixed fixture roots and stage pointer are gone. The verified native archive and Git packet remain; independently copied reviewer files are outside this retired stage. `review.json` records root checks and the explicitly overlapping cross-operation counterexample scope.
