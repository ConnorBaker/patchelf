# Optional relocation contents in the packaging RUNPATH caller

The packaging request can now retain the optional MAIN and PLT relocation tables. Each file independently elects the two roles from its dynamic tags. For each present role the reader returns its declared byte width and the actual bytes at its mapped address. Absence and a present zero-width table give different results. A layout may move a role while preserving this meaning. The independent coordinate control copies the same 144 bytes to two different mapped origins on the same fixture. Changing just DT_JMPREL distinguishes the address-sensitive observation and preserves the contents observation. [Reader and proof](sources/OptionalRoleBytes.lean) · [Control](coordinate-control.json)

The same executable choice sets RUNPATH and then removes it by reading the intermediate file. The successful result proves agreement on the original, intermediate and final contents, together with its inherited RUNPATH, retained strings and symbols, role geometry, eager version-index and paired GNU version observations. The theorem derives success from original source and request evidence. The declared observation covers the bytes of the supported relocation roles. Other loader consumers and architectures require separate observations. [Actual caller](sources/PackagingAppend.lean) · [Useful-source theorem](sources/PackagingAppendUseful.lean) · [Earlier explicit-watch caller](../ordinary-source-rehome/README.md)

Stored text and vacant text use the same compact pool constructor. Rehome may realize the runtime-contents request using a proof about the runtime JMPREL window or a proof about an adjacent window, with the same public contents equation in either case. A separately requested physical adjacent window keeps its own qualifier. The CLI keeps the existing four-argument command and accepts an initial `--runtime-relocations` for the runtime request. [Entry point](sources/PackagingAppendMain.lean)

## What distinguished the designs

- On a no-spare input with JMPREL moved 24 bytes into its original section and shortened from 72 to 48 bytes, the existing compact caller succeeded. The first new design assumed every nonempty role could use the exact-section-start certificate. It rejected this input. The selected caller tries the second sufficient physical cover on the original file. It succeeds and reproduces the historical outputs. A partial dynamic tag triple still refuses. [Rejected candidate and observed failure](counterexample.json) · [Final executions](controls.json)
- All twelve matched earlier tuples kept their dispositions and every successful tuple reproduced both byte arrays. The broader 23-case replay has nineteen successes and four sentinel-preserving refusals. It distinguishes absent, present-empty, and interior PLT windows, original NOW/lazy provider-22 sources and their altered provider-11 controls. Finite native evidence is specific to the fixture and provider. [Actual executions](controls.json)
- A separate source-only witness builds the public applicability predicate from the original bytes and request, with literal successes on stored, vacant, interior and both rehome covers. Seven witnesses use their actual registered policies and do not read an output. The theorem of inclusion compares the current source predicates. Universal inclusion of the historical compact implementation's entire domain remains unproved. [Witness](source-witness/OptionalSourceWitness.lean) · [Seven tuples](source-witness/controls.json) · [Separate audit](source-witness/verification.json)

## Costs and source identity

| Selected scope | Modules | Physical Lean lines | Nonblank |
| --- | ---: | ---: | ---: |
| Executable command | 414 | 35,042 | 32,188 |
| Public source-useful theorem | 413 | 35,022 | 32,169 |
| Command plus independent byte reader | 415 | 35,057 | 32,201 |

The earlier compact command measured 34,687 physical lines. This command costs 355 more, including imported proofs and compatibility. The optional reader contributes 57. Explicit PHDR semantics and transport add 86 across three files, and the new GNU table case adds 39. The main packaging implementation, source-useful theorem and command account for 54 additional lines together. These are source counts. No code retirement or runtime speedup was measured. [Complete per-module deltas](line-deltas.json) · [Build counts](verification.json)

The initial join exposed two compatibility errors in the previous research sources. Copying an older module with the same name omitted two result-details theorems needed by removal. An abbreviation applied a default callback at declaration time, breaking an existing caller supplying its own callback. This package applies the proof edit to the genuine parent and restores explicitly typed optional callbacks. The affected clients were recompiled against the corrected declarations. [Pool removal](sources/PoolRemovalComposition.lean) · [Package sequence](sources/PackageSequence.lean)

The recorded build reused 314 fully matching modules from the ordinary rehome parent and four from the compact parent, and compiled 97 fresh modules with 1,669 audited declarations. All 23,657 transitive bindings of those fresh modules match the selected sources and artifacts. The source-only witness has its own audit outside the 415-module union. The earlier empty GNU acquisition restriction applies to this exact cut. [Verification](verification.json) · [Binding checker](check-bindings.py)

## Replay

Use the pinned Lean 4.36.0-rc2 SDK and mathlib checkout from the ordinary rehome parent. From this directory run the following with absolute paths. Supply the earlier twelve-case run directory and the ordinary rehome package's four original-sequence case directories.

```bash
python3 check-bindings.py
python3 build.py --repo "$REPO" --out "$BUILD" --lake "$LAKE" --mathlib "$MATHLIB"
python3 controls.py --lake "$LAKE" --mathlib "$MATHLIB" \
  --imports "$BUILD/imports" --sources "$BUILD/source" \
  --previous-cases "$COMPACT_CASES" --original-sequence-cases "$REHOME_CASES" --out "$NEW_CASES"
```

The builder also supports `--prepare-only` to reconstitute and validate all selected source files, and `--parent compact|rehome --parent-imports DIR` to reuse a verified build. A differing transitive source disables that reuse.

## Ordinary command applicability

On the original AArch64 provider-22 executable, running the actual four-argument command on this source revision refused and left both destination sentinels intact. Supplying the same file, same text and two fresh destinations with `--runtime-relocations` succeeded and produced the independently verified provider-22 outputs. Both paths have the same successful-result contents contract. Choosing a physical rehome certificate through the normal public command therefore restricts source usefulness. The next comparison places both sufficient certificates behind the ordinary command, retaining the separate lower request for a literal adjacent window. [Same-source replay](root-default-choice.json) · [Independently executed outputs](../ordinary-source-rehome/root-upper-native.json).

Root independently ran the ordinary four-argument successor on that same original executable and request. The normal command now chose rehome and produced both previous explicit-mode outputs byte for byte. The test used the three rebuilt upper modules over the verified 415-module parent. The sibling six-module comparison also changes a proof about optional contents and carries its own verification. [Normal invocation and hashes](root-automatic-cover.json).
