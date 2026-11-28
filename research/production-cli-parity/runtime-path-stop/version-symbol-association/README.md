# Requirement retention does not retain symbol-version selection

This is a scoped observer regression on the `cb0cfbd6` split-safe GNU requirement reader. It is **not** a claim that the ordinary setter changes VERSYM by itself, or a general ELF/loader refinement theorem.

A compiler-produced AArch64 DSO imports `api@VERS_1` and `anchor@VERS_2`. One provider exports `api@VERS_1` returning35 and `api@@VERS_2` returning88. The `old` and `new` directories contain byte-identical copies of that provider. The actual frozen1714 ordinary command sets RUNPATH to `$ORIGIN/new` successfully and preserves35.

The diagnostic changes exactly byte770 in that actual emitted file: symbol ordinal2's VERSYM halfword changes3→2, selecting `VERS_2` instead of `VERS_1`. Both requirements remain present and valid; the target loads successfully and returns88. Neither a changed provider implementation nor a path-dependent provider choice explains the difference.

| File | Native `answer()` | Per-role requirement equality | Complete `PathOccurrences.check` |
| --- | ---: | --- | --- |
| actual normal output | 35 | same as original | accepted from original |
| diagnostic one-byte mutant | 88 | same as original and normal output | accepted from original and normal output |

The last column executes the actual complete pure `Patchelf.CLI.PathOccurrences.check`, including requested path/name meaning, policies, relocation/initial-object retention and version-requirement checks. It is more than a direct `PathVersionNeeds` comparison. It remains a pure publication guard; we do not call it a new ordinary CLI execution or prove all later IO publication obligations. The separately recorded ordinary CLI command emits the correct35 target.

## Why the observation misses it

`PathVersionNeeds.Demand` retains provider, record version, and ordered auxiliary hash/flags/index/name. It never reads the symbol's VERSYM halfword or exported VERDEF meaning. The new `MappedRequirements.demandRows` reads each virtual record through `runtimeBytes`, supporting independent/noncontiguous backing. That fixes acquisition geometry and still leaves this distinct semantic omission.

The active path is `PathOccurrences.check → MappedPathSet.checkElected → PathVersionNeeds.check` (the multiple-path case calls the version check directly). `PathNameMeaning` carries decoded symbol names, not version associations. The DYNAMIC policy normalizes the VERSYM pointer. Initial-object reads do not observe these FUNC symbols. Thus the changed association can pass the complete guard.

`VersionReference.bindings` already resolves a symbol halfword against provider/name/hash/hidden requirements, including last-slot overwrite semantics. Its existing public consumer is `MappedRequirements.Source.meaning`, reached by the i386 NEEDED-replacement reader. `MappedRequirements.elect` requires `i386Pages`, and the RUNPATH caller above does not call that meaning. An import of the module therefore supplies no AArch64 path protection. Moreover, `VersionReference.ordinary` currently hardcodes ELF32 stride16 and offsets12/13/14; it cannot be reused unchanged as an ELF64 classification. This packet does not propose raw ordinal equality as the semantic specification: consistent renumbering can preserve the resolved request, whereas this intervention changes it.

## Portable replay

Provide a native AArch64 C compiler, the frozen editor, pinned Lean SDK, and a source-consistent `cb0cfbd6` import tree with its matching Cli dependency. No product build or Nix-store change is performed.

```sh
python3 replay.py \
  --editor /path/to/frozen-editor \
  --lean /path/to/lean \
  --imports /path/to/coherent/project/imports \
  --cli-imports /path/to/Cli/build/lib/lean \
  --source-root /path/to/observer/lean \
  --cc cc --out /new/temporary/output
```

The output directory must not exist. The runner compiles only the small provider/consumer fixture, runs the real command, derives symbol/count/halfword coordinates from the target's own DYNAMIC, changes one byte, and checks native results and actual Lean observations. It uses SysV `nchain`, not a guessed symbol bound. `commands.json` preserves argv/status/stdout/stderr, including failures; `report.json` binds executable/SDK/source/artifact and generated file hashes. Different compilers may produce different ELF bytes; the recorded replay used the tool versions in its receipt. `recorded-files.tar.gz` includes the actual original, normal output, changed target and provider.

Two clean replay directories reproduced the same five ELF hashes (source/output/mutant and both providers). Recorded historical work and the earlier insensitive one-version control are separate in `historical.json.gz`; they are not passed off as the clean replay. In that earlier control, removing an explicit version still returned35, so a single-version world would have masked the missing association.

`receipts.json.gz` contains both clean runs and source/artefact pins. These executions reuse the owner's31-module coherent source-reverse; this is not an independent cold build. No production source or shared branch was changed. Fixture, replay and probe source counts are in `cost.json`; no proof or runtime-concision saving is claimed.

Root rebuilt the fixture and repeated both the native edit and complete comparison with the integrated f27b60df executable and its own compiled project modules. The source and untouched ordinary output returned 35, the one-byte intervention returned 88, and the guard accepted all three comparisons. [Integrated replay](f27b60df.json).

## Ordinary path edits with a shared version word

Changing RUNPATH can change a relocation's effective symbol version even when both candidate directories contain identical libraries. On the source derived by `alias-source.py` from the archived `source.so`, the original call returns 35. The normal 055b edit returns success but changes that call to 88. The pinned C++ editor also returns success and its output crashes in the same native probe. The ffee editor diagnoses the changed binding and preserves the destination. [Exact statuses and hashes](alias-tail.json).

There are two constructive controls. On a source whose declared table already contains the runtime halfwords, the ordinary candidate needs only a pointer change. On the distinct source above, the declared halfwords remain untouched and a ten-byte copy into the mapped DYNAMIC tail after its first terminator suffices. Run `python3 alias-tail.py alias.so edited-by-055b.so fresh-output.so` after preparing `alias.so` with `python3 alias-source.py source.so alias.so`. The second output returns 35, passes the actual ffee comparison against the original, and reissuing the edit preserves all bytes. Neither experiment establishes that arbitrary tail bytes are free: admission must account for their elected readers. Automatic repair is still open in ffee. [Pointer-only case](ordinary-overlap/README.md) · [Tail construction](alias-tail.py) · [Recorded results](alias-tail.json).

## The external requester chooses an export version on a provider with no relocations

A GNU-linked provider has **zero relocation rows**. A separate requester calls its `api@V1` and gets 35. The provider requires `libmarker.so`; the old and new path directories contain identical copies. The two originals have the same five version halfwords. On one, `DT_VERSYM` selects the declared section. On the other, it selects the same bytes near the provider's active DYNAMIC rows. Export ordinal 1 then gets its version index from the low halfword of `DT_RPATH`, 15. The two named version definitions assign index 15 to V1 and 29 to V2. The provider has a single definition named `api`. [Fixture, original acquisitions and caller](export-reader.py)

Both the selected executable and the trial that enrolls VERSYM for local relocation ordinals (`ec1700f44292`) accept ordinary `--set-rpath '$ORIGIN/new'` on both originals and print the requested path. With the shared word, changing the tag to `DT_RUNPATH` changes the export's version to 29. Default `dlsym(api)` still returns 35. Explicit V1 changes from 35 to absent and explicit V2 from absent to 35. The outside requester fails to load under both lazy and eager binding. Repeating SET gives identical bytes. The declared-section control and a forced same-mode edit preserve the original answers. A one-pointer repair on the changed file redirects `DT_VERSYM` to the unchanged original array in the declared section and restores all three queries and the requester call. The external subscriber reaches a versioned export even when there are no local relocation ordinals to enroll. These results concern this exported definition, loader and requester. Reproduce on GNU AArch64 with `python3 export-reader.py /absolute/path/to/patchelf` from this directory. [Public command and repair replay](export-reader.py)

## Does a version word need the same file offset at every page size?

An independent control moves the original five export version words to VA 0x30000. A later readable LOAD at VA 0x33000 supplies the original file page or an alternate page depending on its `p_offset`. The two inputs differ by one byte at file offset 0x12a. On the second input the elected VERSYM word for export ordinal 1 reads file 0x20002 at 4 and 8 KiB and file 0x30002 at 16, 32 and 64 KiB. Each contains 15. The existing selected SET performs the edit, prints the new path, and the external call returns 35. The trial `df021127` accepts the single-origin input and produces the same bytes as its predecessor, but refuses this split input. The host uses 4 KiB pages. The other readings come from the project's page semantics applied separately to the input and emitted files. [Setup and ordinary package observations](export-reader.py) · [Fresh VERSYM pointer and per-page acquisition](VersionWordWorlds.lean)

Changing just the halfword at the second origin from 15 to 29 gives a stronger control. The original version index now depends on the page size. Re-electing the version pointer after the earlier setter yields the same sequence, 15, 15, 29, 29, 29, and the 4 KiB external call still returns 35. A preservation contract can keep each supported world's own original answer. A solution that redirects every world to a single common spelling or version value would need additional original evidence. Run the two historical comparisons with `python3 export-reader.py ORIGINAL` and `python3 export-reader.py --uniform SINGLE_ORIGIN`. Run the per-world acceptance check with `python3 export-reader.py --candidate CANDIDATE`. These checks use the pinned, built Lean theory and require `lake` on PATH. [Original resource projection](../../../../theory/ElfTheory/LoadMapping.lean#L100)

The per-world trial `07771d606d7a` passed this complete `--candidate` replay. In particular, it preserves the externally imported V1 on the path-tag alias by using the original declared copy, and it retains the nonuniform five-world answer when the active version word already has working separate origins. Withdrawing only the new marker makes the changed package fail to load. [Ordinary argv, fresh file reads and native call](export-reader.py)
