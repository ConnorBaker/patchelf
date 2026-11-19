# Does removing a path require a smaller DYNAMIC table?

**Use capacity-preserving removal as the first candidate for the standalone `None` proof.** Both candidates remove the leading path from the ordered dynamic entries. Keeping the declared capacity also preserves a usable trailing slot. Two independent current files accept capacity-preserving removal and fail to decode after a 16-byte capacity reduction. This decision concerns the bounded AArch64 ELF64 little-endian experiment and authorizes further research. Production migration and standalone useful-source success remain open.

The existing `CheckedGapInsertion.Effect` reads the source and result at the **same original watch**. It compares the ordered entry meanings, versions, GNU answers, file size and watched data, code and page observations. DYNAMIC capacity participates in selection and writable protection checks. Reading a changed capacity can also affect a GNU answer when an observed local symbol refers to the DYNAMIC section. [Actual checked operation and interpretation](../named-schedule/sources/CheckedGapInsertion/CheckedGapInsertion.lean) · [retained context transport](sources/ShrinkObserver.lean)

## A policy ablation using the same reader

The fixed candidate calls `FixedRootRemoval.remove`. It shifts the live tail and its residual terminator forward one row, retaining the root and both declarations. The compact candidate calls that very same operation, then changes PT_DYNAMIC file size, PT_DYNAMIC memory size and SHT_DYNAMIC size by 16 bytes at the same root. These candidates support a tight source table with exactly one leading path. The upstream operation handles additional patterns including multiple paths and has architecture-specific behavior. [Compact candidate](sources/SameRootShrink.lean) · [fixed candidate](../../../../FixedRootRemoval.lean) · [source and target raw prefix law](sources/FixedRemovalMeaning.lean)

| Input and request | Keep declared capacity | Reduce by 16 |
| --- | --- | --- |
| Four sources × RPATH/RUNPATH × empty/`xxxxxxxx`; checked insertion then removal | All 16 restore original ordered meanings and preserve the watch, code and page observations. Capacity 432, live rows 25. | Same outcomes on all 16. Capacity 416, live rows 25. |
| Ordinary `/example` intermediate; extra read-only LOAD of width 415 | Both the ordinary and modified files pass the full effect. | Both pass. |
| Extra LOAD of width 416 or 417, covering the same root address | Both pass the full effect. The 432-byte range still elects one owner. | Both target Boundary reads fail. The 416-byte range elects two owners. The source qualifier refuses these cases before construction. |
| A local DYNSYM section symbol refers to DYNAMIC in an independently supplied removal source | The full GNU view and all other requested or retained observations agree. | The shortened descriptor changes the observed GNU view; the other fields agree. The full effect refuses the result. |
| Extra LOAD of width 432 | Source Boundary fails. | Same source failure. |
| Follow ordinary removal with the existing trailing-slot `Some(runpath,/example)` operation | Succeeds with the full effect at the original watch, 26 live rows, capacity 432. | The allocator returns `no joint trailing capacity`. |

The path, context election, reader and file size are held fixed within each pair. The extra LOADs are generated on a **current removal input**, after a successful ordinary insertion. Their acceptance by the insertion source qualifier and their native-loader behavior are outside this evidence. The complete compact context source witness is also evaluated on each valid current input. [Driver](sources/ShrinkPolicyRun.lean) · [later insertion](sources/TrailingSlotClient.lean) · [requests, input hashes and exact results](observations.json)

The GNU control first invokes the public `Some(runpath,"xxxxxxxx")` qualifier and operation on the ordinary fixture. On that exact output the two removal policies agree. It then renews the removal test on a separate input changing symbol 1's section index to 17 and its value to the actual DYNAMIC address 130080. The original program still supplies the watch. That removal source has a valid current meaning and fails the first operation's `hashRoleCheck`. The test distinguishes the standalone input domain from the image of the useful insertion theorem. [Public GNU observer control](role-control/NonePolicyMain.lean) · [mutation and observed fields](gnu-extent-observations.json)

Upstream master at `2b4b49d3` compacts active entries in place. On the pinned ordinary and shared-suffix cases its `--remove-rpath` retains capacity 432, removes the tag and leaves the old string. Its zeroing of the freed active slots can give a different first NULL payload from the fixed Lean candidate's preserved residual stop. It also corrects a moved MIPS slot-relative pointer. The directory-filtering command `--shrink-rpath` has its own filesystem-dependent behavior. [Upstream implementation](https://github.com/NixOS/patchelf/blob/2b4b49d36b62690860414dd127f567be4f1f3208/src/patchelf.cc#L1772-L1806) · [portable upstream controls and hashes](../typed-program-rows/evidence/shrink/observations.json) · [scope of the two commands](../typed-program-rows/evidence/shrink/scope.md)

## What has been proved

For compact removal, `construct_read_dynamic` reaches the actual header-first dynamic read from source resources. `observe_same_root` reaches the actual retained observer from source interval, permission and page resources **and internal equations** describing a successfully decoded target Boundary. Those equations include the selected root, program and section rows, names and dynamic pool. The finite inputs exercise a proof-valued source qualifier. An unconditional source-to-Boundary theorem yielding those equations, the whole GNU effect and the standalone public success theorem remain open. [Header-first dynamic read](sources/ShrinkDynamicRead.lean) · [observer theorem and exact premises](sources/ShrinkObserver.lean) · [source admission](sources/ShrinkContextAdmission.lean)

A history-aware undo has a shorter specification. A certified insertion from a pathless source determines the complete inverse effect when the caller supplies the saved original bytes and source read. This theorem establishes a lower bound for a transaction with saved history. A standalone removal receives the current file and must still compute a result from that file. [Saved-original lower bound](history-control/SavedInsertionUndo.lean)

For fixed removal, the kernel theorem currently establishes the emitted dynamic prefix and its actual stop at any sufficient traversal fuel. The unchanged declared dimensions suggest a shorter proof. Reuse the known source header, program and section selections after establishing that their actual byte supports avoid the shifted interval. Then transport the *unchanged* pool, version, symbol, GNU and retained observations on their elected supports and derive actual Boundary success. Shared ranges still need proof. The prior public Path theorem uses an allocating `DirectMetadata.computeCaptured` and a different `PathEffect`. It cannot supply the same-size, same-watch result for this shift by substitution. [Raw theorem](sources/FixedRemovalMeaning.lean) · [checked caller](../named-schedule/sources/CheckedGapInsertion/CheckedGapInsertion.lean)

## Cost and verification

Counts include each imported project Lean source once, including erased proofs. SDK and mathlib sources, generated code, provenance and diagnostic scripts are excluded. Physical lines measure source cost. The common caller comparison adds the compact writer to the same checked reader. The proof rows below have different endpoints and cannot support an end-to-end concision claim.

| Endpoint on the pinned 313-module parent | Modules | Physical lines | Outside parent |
| --- | ---: | ---: | ---: |
| Checked caller with fixed writer | 110 | 13,250 | 0 |
| Same caller with compact writer available | 111 | 13,287 | 37 |
| Fixed emitted prefix theorem | 84 | 10,973 | 65 |
| Compact header-first dynamic read | 201 | 20,606 | 711 |
| Compact dynamic read and conditional retained observer | 219 | 21,682 | 1,049 |
| Same plus proof-valued compact source qualifier | 221 | 21,795 | 1,162 |
| Same plus both comparison drivers | 223 | 21,863 | 1,230 |

An exploratory count searched across reviewer directories and accidentally selected a 181-line `TypedRuntimeEntries` instead of the 197-line accepted source under the same module name. It undercounted the affected proof cones by 16 physical lines. The counts above resolve every inherited file from the selected source manifest. The package builder rejects an additive module that shadows a parent name.

The portable build reconstructed all 21 added modules and reused 202 source-consistent transitive dependencies. It audited 348 newly owned declarations for the three standard axioms and jointly imported the proof closure and each of the two main comparison drivers. The separate GNU control adds 27 Lean source lines and uses the established parent’s literal public-insertion qualifier. Its actual invocation and mutation are in the replay script. This is a research build and finite replay by the removal reviewer. [Pinned sources](sources.json) · [generated physical and nonblank counts](costs.json) · [build summary](build-summary.json)

## Reproduce

Use the accepted 313-module parent source bundle and its matching source-consistent build, the pinned Lean 4.36.0-rc2 SDK, and mathlib at `25af27fb7047bced697eba2c9c7932584be12c21`. The [public insertion package](../useful-public-insertion/README.md) documents the parent build. The package rechecks the complete source catalogue, toolchain and CLI classification. Its own roots replace the parent's entry list. An initial byte-for-byte parent manifest check rejected the public parent's different root selection although all 313 compilation inputs agreed. The replay now checks those compilation inputs directly. The parent bundle must also supply the four original fixtures. The committed sibling package supplies the ordinary `/example` intermediate. Every build and replay writes to a new directory.

```sh
python3 build.py --parent-bundle "$PARENT_BUNDLE" --parent-build "$PARENT_BUILD" \
  --lake "$LAKE" --mathlib "$MATHLIB" --out "$BUILD_ROOT"
python3 -B replay.py --bundle "$BUILD_ROOT/bundle" --build "$BUILD_ROOT"/successor-* \
  --parent-bundle "$PARENT_BUNDLE" --parent-build "$PARENT_BUILD" \
  --lake "$LAKE" --mathlib "$MATHLIB" --out "$REPLAY_ROOT"
python3 costs.py "$PARENT_BUNDLE" | diff - costs.json
```

The replay constructs requests and the extra LOAD fixtures from pinned bytes. It independently checks the source hashes before and after the commands, every result string and each executable's exit status. [Build instructions in code](build.py) · [fixture generator and checks](replay.py)
