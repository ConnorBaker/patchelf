The [shared actual ordinary/forced literal command proof](../shared-modes/README.md), 88cdd4c3, is rebound to selected **608d6f6dfcf3549ed7ead9c847b8867c65ab319f**. Product sources and executable equal **fc6bd7d7971bffb0abd9c5481ff08953eb931cf5**; 608 adds the debug regression test. The immutable native is `/tmp/patchelf-debug-set-JFv5c3NR/frozen`, SHA256 `0ee901070dc593fc4643fd123315b88bb20fd49199c515b0d7c405102bbf6c1b`. No new product or native build was performed here.

The actual `FlagArgs.ordinaryPathSet` now shares the path-publication and preferred-path eligibility predicate, admitting `--debug` consistently. The only research-source adaptation adds that existing predicate to the existing `ForcedPublish.preferred` simplification. All other **119** research sources are byte-identical to the shared-mode parent, including `FileSource`, `qualifyFile`, `Literal`, `originalCommand`, both parser branches and the raw-reference wrapper. `source-identity.json` records those hashes. Neither equal-spelling qualification nor an after-the-fact target check replaces the original changed-spelling useful-source conditions.

The API is still `OriginalComparison.ForceCLI.originalCommand src text dest file (force : Bool := true)`. False certifies the real literal ordinary `--set-rpath`; true certifies the real literal `--force-rpath --set-rpath`. Both append `--output dest file`. It returns the existing source resource and an actual `runFlags` publication equation, sharing parsing, input reading, state/action, fitting construction, structural validation and publication proofs. Its default remains the former forced mode.

The literal domain is unchanged: request text contains no U+FFFD and does not start with `@`; destination is nonempty and does not start with `@`; input filename is neither `--help`, `-h`, `--version`, `--replace-needed`, a recognized switch nor an operand. This is a literal-command theorem, not arbitrary raw argv or `@file` ingestion. The unchanged source profile requires one original opposite-tag fitting path and all inherited original validity, source/request and retained-observation resources. Same-tag replacement and identity paths still have distinct applicability; a common Bool parameter does not prove whole applicability on the same original in either mode. Changed spelling retains the original cache-free action restriction; equal-spelling conversion retains its conditional cache policy and trailer qualifications.

Fresh strict compilation rebuilt **all 21 affected research modules** against the exact new Flags artifact; no unrelated product module was rebuilt. The 229-node catalog checks 490 project and 254 SDK edges, 138 fresh recorded input facets, 207 unchanged inherited nodes and the one new verified product node. The new Flags producer's complete setup-selected **315** project import facets agree with this overlay; all 109 imported product/Cli source nodes are checked. Three roots independently kernel-replay: `ModePublication`, `FileCommand`, `RawMode`, with only the standard three axioms. The bundled archive audit reconstructs and verifies the same selected graph and three kernels. SDK remains pinned Lean 4.29.1 `f72c35b3f637c8c6571d353742168ab66cc22c00`.

| Actual imported root | Modules | Physical / nonblank | Delta from 88cdd4c3 |
| --- | ---: | ---: | ---: |
| ModePublication | 225 | 41,495 / 37,524 | +1 / +0 |
| RawMode | 228 | 41,787 / 37,774 | +1 / +0 |

The research source/import cost is unchanged; the physical-line increase is a product blank line. No omitted proof/adapter cone is credited as retired.

On the unchanged 15-source corpus, each mode admits 11 certificates and safely refuses four. All 22 emitted files match this native product exactly, all eight native refusals retain destination sentinels, and all inputs retain their hashes. Six actual source/proof/native loads select the requested versioned provider (`answer()` 35→71, retaining VERS_1 rather than default VERS_2=88) and retain unrelated `second_need()`=99. These are function-call controls, not object-value controls.

Both original-source 2×2 crosses were rerun: source tag 15/29 × requested 15/29 × equal/changed spelling, with and without a cache. Each of the two grids runs 16 native commands (32 total), all successful; one preserves differing linked/page-shadow origins, the other synchronizes all original elected tag cells through the actual shared reader. Four cache-free opposite-tag cases qualify in each; the mixed-origin grid also admits one cached equal conversion. Same-tag and other cached/trailer native successes remain explicitly outside the current qualifier. All equal requests preserve the exact cache note, and changed requests remove it, in both grids. Four additional `--debug` or PATCHELF_DEBUG commands produce exactly the source-certified bytes. Explicit `--debug` argv is finite compatibility evidence only; the literal argv theorem has no such flag.

Run the following using explicit exact product/import/SDK/native inputs. This packet consumes adjacent immutable `shared-modes` sources/fixtures; the canonical parent commit is 88cdd4c3. All output stages must be distinct from inputs:

```sh
python3 replay.py --product FC6_LEAN --parent-imports SHARED_MODES_LIB --sdk SDK --stage STAGE
python3 exercise.py --sdk SDK --imports STAGE/lib --native FROZEN_FC6 --stage CONTROLS
python3 cross-replay.py --sdk SDK --imports STAGE/lib --native FROZEN_FC6 --stage CONTROLS
python3 cross-replay.py --sdk SDK --imports STAGE/lib --native FROZEN_FC6 --stage CONTROLS --synchronize
python3 ../shared-modes/cache-audit.py CONTROLS/cross.json
python3 ../shared-modes/cache-audit.py CONTROLS/cross-shared.json
python3 debug.py --native FROZEN_FC6 --stage CONTROLS
```

`--verify-existing LIB` additionally audits an already rebuilt exact graph; the recorded audit used the freshly rebuilt 21-module source-reverse. The exact portable exercise and debug driver were also run from this packet. The earlier 3b proof/native observations remain immutable comparison evidence. Whole suites, migration, full ordinary applicability and broader ELF/loader adequacy are not claimed here.
