# Production resolution-cache parity checkpoint (2026-11-19)

For the current research, see the [independent NOTE eraser and composed path edit](shared-realization.md), the [real loader replay](loader-resolution.md), and the [selected public command](../../theory/README.md#executable-semantics-and-entry-points). The November 26 [dedicated-cache derivation](dedicated-package.md) gives the preceding construction and its package tests.

This track implements upstream's **persistent** `.note.nixos.ldcache` feature in
production. C++ mutable implementation caches are not an architectural requirement.
The reference is official patchelf master
`2b4b49d36b62690860414dd127f567be4f1f3208`, `src/patchelf.cc` blob
`1e55df093aa8b289fe3c44417b3ac141547105be`: note construction/search at
2281–2587, cache removal at 2310–2370, and symbol index transport in
`rewriteHeaders` around 1490. These are finite executable parity changes, not a
formal ELF realization theorem or a concision acceptance result.

## Actual behavior and consumers

`lean/Patchelf/Elf/ResolutionCacheIO.lean` reads the selected last RUNPATH, or
last RPATH if RUNPATH is absent, and ordered DT_NEEDED occurrences up to DT_NULL.
The resolver retains path and dependency duplicates, includes trailing empty path
components, skips dependencies containing `/`, sorts descriptor keys, and uses
real POSIX `access(2)`. Relative/empty/token paths and inaccessible or hwcaps
search directories produce hints. Exact candidates need readable files; this
feature does not inspect candidate ELF machine identity. Existing bounded note
descriptors are compared for idempotence; a different or unreadable descriptor
fails before publishing output. Missing path/dependencies/resolutions warn and
leave an uncached input unchanged; the same situations with an existing note fail
as stale. No native loader equivalence follows merely from those comparisons.

`ResolutionCache.lean` appends a read-only LOAD containing the relocated PHT and
note. It sets PT_PHDR coherently using the original first-LOAD bias, preserves
existing file payloads, moves the nonallocated name table, and appends the note
section and SHT. Removal scrubs the old note bytes, removes matching cache LOAD
and NOTE occurrences, compacts raw PHT/SHT rows, updates section links and
relocation target indices, and transports **both static and dynamic symbol**
section indices. Raw copying preserves otherwise-unparsed fields and physical
DYNAMIC slots after DT_NULL.

`CLI/Flags.lean` stages invalidation before the relevant mutation and reparses
cleaned bytes. Path no-ops and tag-only conversion retain cache; actual path
changes, path removal, absent-path shrink, matching needed removal/addition and
non-suffix replacement drop it. A changed version-need filename invalidates even
when a DT_NEEDED suffix change alone would retain cache. `NeededReplacement.lean`
resolves every request against original linked pools and performs simultaneous
replacement, including version-only matches and distinct version string pools.
Legacy subcommands use that same planner. Legacy's existing-string reuse policy
is retained explicitly (`plan ... true`), while upstream flags retain the upstream
allocation policy. This does not change invalidation events.

The flag integration transports elected program occurrence identities across
cache header edits rather than searching again by equal names or ranges. The
later observer remedy `e46b13f` additionally carries one elected set of source
byte observations through subsequent NEEDED edits; that independent commit is
not included in this checkpoint's `9bed58f` source.

## Explicit supported profile and remaining coverage

Production cache parsing/construction is ELF64 little endian, with UTF-8 path and
dependency text. Realization requires a LOAD, a nonnegative page-aligned first
LOAD bias, power-of-two page size at least four, at most one PT_PHDR, ordinary ELF
header counts, a nonallocated section-name table, word fit and at most 64 MiB
padding. These are supported-profile/realization restrictions, not general ELF
validity. This producer remains separate from the bounded AArch64 research
Path/Needed proof and its actual useful-source theorem.

Cache removal rejects affected SHT_GROUP membership or SHT_SYMTAB_SHNDX payload
references until their transport is implemented. Unaffected payloads survive,
and the first GROUP word is flags. The guard is a supported-profile restriction;
it does not establish universal hidden-consumer safety. In particular, debug,
processor-specific, unknown raw section consumers and arbitrary malicious aliases
have no complete preservation theorem. The four guard controls construct bounded
raw consumer words; they are not native-loader evidence for GROUP-bearing files.

## Verification scope

The production SDK is Lean 4.29.1, with a system C compiler for the nine-line
POSIX shim. Production builds were strict successful Lake builds after removing
the complete affected project source-reverse artifact closure from an established
consistent parent; immediate object identity was not used as the reuse rule.

Checked-in portable controls:

* `lean/tests/cases/59-cli-resolution-cache.sh`: 42 differential CLI construction,
  descriptor, idempotence, stale rejection, invalidation, scrubbing and static
  SECTION-symbol ownership comparisons when the native reference is supplied.
* `60-cli-cache-legacy.sh`: 11 legacy invalidation/source-immutability controls.
* `61-cli-cache-index-guards.sh`: four affected/unaffected GROUP/SHNDX controls.
* Original `10-cli-replace-needed-reuse.sh` remains unchanged and passes: the
  legacy existing-string and file-size behavior was preserved.

Run from a clean checkout with the pinned SDK on PATH:

```sh
cd lean
lake build patchelf
PATCHELF_C_BIN=/path/to/pinned/upstream/patchelf sh tests/run.sh
```

The six official `build-resolution-cache*.sh` scripts also passed on the joint
class/placement executable `ac868e5` plus `078af18` (SHA-256 recorded in the
manifest). They use actual native PIE, non-PIE and SECTION-symbol fixtures and
execute the emitted programs. That executable includes independent mapped-dynstr
growth fixes, and is not falsely identified as this checkpoint's exact binary.
Earlier exact `752f40f` ran four of six successfully; its two LOAD-coverage
failures remain recorded. A first placement fix reached five of six; the remaining
flag-needed direct encode bypass was separately corrected before all six passed.
The exact `9bed58f` production controller passed 63 cases, failed zero and skipped
two (unsupported fixture/profile cases). The result and exact selected sources are recorded in
`evidence.json`; later root integration must be rebuilt and tested independently.

No source reduction is claimed. The manifest generates exact physical/nonblank
counts for selected new runtime/build/test files only; this is not a whole import,
proof or production retirement accounting.

## Can BUILD reuse the selected theory's readers and allocation?

The note describes ordered search alternatives in an installation. Each directory contributes an exact readable path or a deferred hint for each searched NEEDED occurrence. Repeated directories and repeated occurrences contribute repeated evidence. The 45-line `ResolutionSearch` uses a monad-polymorphic fold and `Std.TreeMap` for unsigned-byte key order. The filesystem provides the external observations. The selected theory already reads the named note and the ordered runtime descriptors on compatible pages. [Resolver](../../editor/Editor/ResolutionSearch.lean#L13-L43) · [Reader](../../editor/Editor/ResolutionView.lean#L65-L88) · [Upstream loop](https://github.com/NixOS/patchelf/blob/2b4b49d36b62690860414dd127f567be4f1f3208/src/patchelf.cc#L2390-L2469)

On November 26 the selected command's reachable project Lean sources occupied 5,070 lines and 265,218 bytes in 38 modules. Importing the broad builder as written adds four modules, 2,070 lines and 120,854 bytes. Both counts exclude the SDK and native bridge. The POSIX path test is already linked. A second count follows `ConstantInfo.getUsedConstantsAsSet` recursively through the four extra modules in the elaborated 4.36.0-rc2 environment. It unions the inclusive source intervals returned by `findDeclarationRanges?`, including attached docstrings. This measures the existing declarations, before any new interface, imports or architecture changes. Dynamic and ResolutionNote Git blobs were `528742192` and `da2c1d911`. [Builder](../../editor/Editor/ResolutionCache.lean#L7-L23) · [POSIX bridge](../../editor/Editor/output.cpp#L16) · [Lean dependency collector](https://github.com/leanprover/lean4/blob/v4.36.0-rc2/src/Lean/Util/FoldConsts.lean#L67-L76)

| Elaborated root | Dynamic source lines reached | Reason |
| --- | ---: | --- |
| `memorySupport` | 628 | Original image, symbols, hashes, multiple architectures' relocation readers, RELR and unwind information. [Source](../../editor/Editor/Dynamic.lean#L749-L934) · [Relocation query](../../editor/Editor/Dynamic.lean#L403-L578) |
| `freshPlace` | 132 | Placement of fresh LOAD and program headers, including original mapped/header readers. [Source](../../editor/Editor/Dynamic.lean#L991-L1109) |
| `namedNames?` | 106 | Named input must also agree with mapped owners. [Source](../../editor/Editor/Dynamic.lean#L163-L172) |
| `ResolutionNote.publish` | 749 | Union of storage, placement and witness dependencies. [Source](../../editor/Editor/ResolutionNote.lean#L9-L88) |
| `ResolutionCache.build` | 765 | Across all four modules the declaration spans total 892 lines (765 Dynamic, 77 ResolutionNote, 33 ResolutionSearch, 17 ResolutionCache). Including `publish_reads` and `publish_same` brings the combined union to 907. [Builder](../../editor/Editor/ResolutionCache.lean#L7-L23) · [Public laws](../../editor/Editor/ResolutionNote.lean#L90-L97) |

For upstream source lookup, use the two optional named sections and apply existing `queryWords`, `pathRows` and `queryName` to every retained row in order. `withPath` alone skips a later RPATH following a RUNPATH, whereas BUILD reads that operand even though RUNPATH wins. Missing named sections select the warning/stale case. Agreement with loader owners is an additional condition for a cache used by that loader. [Named readers](../../editor/Editor/NamedDynamic.lean#L128-L192) · [Upstream behavior](https://github.com/NixOS/patchelf/blob/2b4b49d36b62690860414dd127f567be4f1f3208/src/patchelf.cc#L2386-L2416)

For an existing eligible PT_NOTE, seek its original record sequence followed by the new record in an already readable LOAD tail. Register the new record in the section directory. Existing `Header.readableTail?` supplies the bounded extent and original page checks. Selected `Removal.subscribers?` can enroll original ELF64 little-endian x86-64/AArch64 object and RELA observations for the complete set of touched payloads and headers. Its physical spans still require the same virtual mappings at final publication, for which the theory has `LoadMapping.agrees`. The candidate needs both original held bytes and fresh named/runtime reads of the resulting file. [Tail](../../editor/Editor/Header.lean#L229-L259) · [Subscribers](../../theory/ElfTheory/Removal.lean#L97-L105) · [RELA scope](../../theory/ElfTheory/RelocationTargets.lean#L5-L21) · [Page projection](../../theory/ElfTheory/LoadMapping.lean#L47-L72)

I estimate **150–220 additional executable Lean lines** for this narrower class: the existing 45-line search, roughly 50–65 for the original note prefix, record and directory registration currently at ResolutionNote lines 15–39 and 48–73, and roughly 55–110 for name input, retention, repeat/stale handling and public dispatch. This estimate excludes a new constructive public source theorem. Stock Nix zlib first BUILD needs a new PT_NOTE and lies outside this candidate. Its archived two-schedule public source theorem requires placement resources and an external filesystem snapshot. [Current producer](../../editor/Editor/ResolutionNote.lean#L15-L85) · [Stock zlib source](../compact-editor/resolution-note/first-build/affine-resource/PackageFirst.lean#L11-L45) · [File theorem](../compact-editor/resolution-note/first-build/affine-resource/FileFirst.lean#L7-L25)

I replayed the public broader executable (SHA-256 `052d8aa8a63d64dd65d860098e67a44fde4677a648020e3aa7d5f31e3bee3d70`) on a GNU BFD-linked AArch64 ET_EXEC. The C program prints `zlibVersion()` and external byte `elf_count`. A second assembly object declares `.global elf_count`, `.type elf_count,%object`, `.set elf_count,0x400000+i`, `.size elf_count,1`. Linking with `cc -fno-pie -no-pie -fuse-ld=bfd -Wl,--export-dynamic,-rpath,$z` and installed Nix zlib 1.3.2's `$z/libz.so.1` creates an absolute one-byte ELF object. On each original, the selected `Removal.original?` and `Removal.subscribers?` with the entire file as target marked exactly the chosen byte among the four below. On the separate archived DSO geometry, a fresh process also verified the named note bytes at offset 1104 in the loader's mapped PT_NOTE and called zlib 1.3.2. [Linked DSO controls](../compact-editor/resolution-note/first-build/load-tail/packages.py) · [Process reader](../compact-editor/resolution-note/first-build/property-carrier/call.c)

| Original header subscriber | Actual broader BUILD | Observed execution |
| --- | --- | --- |
| 56, low e_phnum byte | 9 program headers before and after, note offset 2,792 | Printed `1.3.2 9` both times |
| 57, neighboring high byte | 9 → 10 program headers, note offset 197,236 | Printed `1.3.2 0` both times |
| 60, low e_shnum byte | Refused section registration and preserved destination sentinel | Original printed `1.3.2 29` |
| 61, neighboring high byte | 9 → 10 program headers, note offset 197,236 | Printed `1.3.2 0` both times |

All six pinned upstream `build-resolution-cache*.sh` scripts passed on this broader executable, invoked through their original shebangs on newly compiled upstream C fixtures. They exercise other commands too, including path/dependency invalidation and SECTION-symbol retention after subsequent growth. The tail-only proposal has no implementation or measured public coverage. [Six upstream tests](https://github.com/NixOS/patchelf/tree/2b4b49d36b62690860414dd127f567be4f1f3208/tests) · [Page-padded ET_EXEC](https://github.com/NixOS/patchelf/blob/2b4b49d36b62690860414dd127f567be4f1f3208/tests/build-resolution-cache-no-pie.sh)

## First BUILD from a single original NOTE carrier

A bounded Lean constructor produced the first cache requested by each of the six pinned upstream scripts. Its input meaning is the ordered dependency and search-path names through the named, section-linked and mapped string tables. These must agree. The existing resolver observes the installation through its POSIX predicates. A new named section contains the resulting record. The original PT_NOTE contributes its original payload followed by that record through both its file coordinates and each backed page-size mapping. All original NOTE sections retain their complete payloads. The monadic directory fold and unsigned-byte dictionary order already come from Lean and `Std.TreeMap`. [Construction](TailBuild.lean#L9-L25) · [Requested observations](TailBuild.lean#L80-L110) · [Resolver](../../editor/Editor/ResolutionSearch.lean#L19-L45)

The constructor elects the carrier and available LOAD tails from the original file. It uses `Removal.subscribers?` for original byte ranges, `Header.readableTail?` for available space and `LoadMapping.agrees` for original page mappings. The source-only theorem `from_room` says that when the packet fits, the later directory writes miss it, and all writes agree with enrolled original regions, the complete packet is present in the emitted file and each such region retains its bytes. It uses the existing `splitWrite` and `OldStorage.emit_keeps`. The paired named/runtime success law still needs the two final note readings and the mapping check. A sufficient original resource entailing all three checks remains open. [Physical condition and proof](TailBuild.lean#L49-L78) · [Mapping equation](../../theory/ElfTheory/LoadMapping.lean#L48-L72) · [Earlier packet proof](../compact-editor/resolution-note/first-build/load-tail/Backing.lean)

The section registration and program-header writes specialize the broad builder to one original four-byte-aligned PT_NOTE, an existing LOAD tail and a nonallocated section-name table. The final directory must fit the address width. The new part is the choice from original tail offers under original subscribers and the requested extension of the existing NOTE readings. The section registration could be factored out of the broad builder if the trial enters production. Inputs needing an additional PT_NOTE, repeat BUILD, stale diagnostics and cached mutations require additional laws. [Specialization](TailBuild.lean#L27-L47) · [Existing writer](../../editor/Editor/ResolutionNote.lean#L48-L78)

Research binary `31fb9c802076d934c2c7fa825b1b66254e1b07bb91be20ad2f75d9767b718ee2` ran with a dispatcher routing only BUILD to the experiment. Other argv went to the selected theory at `f148ce904`. The six unmodified upstream scripts used their own path expressions, fixtures and interpreters in private directories. All six first BUILDs succeeded. The no-PIE and search-hint scripts passed completely. The edits and symtab scripts encountered a refused cached SET. The other two scripts encountered a subsequent refused BUILD, which may be an expected stale-input test before the final script failure. The selected binary still has no BUILD option. [Harness](tail-replay.py) · [Pinned upstream scripts](https://github.com/NixOS/patchelf/tree/2b4b49d36b62690860414dd127f567be4f1f3208/tests)

The new section packet was byte-identical to upstream on the PIE, page-padded non-PIE and executable with emitted relocations. In these additional controls private libfoo had its own `$ORIGIN` search path for libbar. From `/` with an empty environment, all three originals, three candidate outputs and three C++ outputs exited 46. With their private provider directory withdrawn all nine exited 127 and reported missing libfoo. On a separately linked ET_EXEC an exported byte at the low program-header count continued to read 9. At the high section-count byte it continued to read 0. The low section-count byte originally read 29 and refused the assignment, retaining the destination sentinel. The process runs exercise the host loader. The other compatible page sizes have executable model checks. [Programs, packet comparison and provider withdrawal](tail-replay.py#L77-L157)

The selected command's project imports already include every dependency apart from the 45-line resolver. With the 126-line experiment including its proof and two-path test entry, the increment is 171 lines and 9,802 bytes. The earlier broad-builder measurement counted four additional modules totaling 2,070 lines and covered more representations and repeat requests. The trial adds zero lines to the selected product. The kernel checker accepted its theorem. With the pinned SDK on PATH and a built selected theory, run `python3 -B research/production-resolution-cache/tail-replay.py /path/to/configured/upstream/tests /path/to/upstream/patchelf`. The private native links the selected command's current project objects and resolver. The replay deletes its scratch directory. [Build and kernel check](tail-replay.py#L20-L44) · [Selected receipt](../../theory/tests/upstream-suite.json)

## What reached the ordinary command?

At `0024dfa8a`, BUILD runs after the dependency and path edits and resolves the resulting named entries. The constructor selects a carrier in the original ordered list of program notes. It requires the named cache to expose the new descriptor, the elected segment's old file and mapped payloads to acquire the new record, and every other decoded note to keep its bytes. Both editors use one directory writer and one resolver with the same warning and publication sequence. On three linked files the refactored broader editor returned byte-identical first and repeated BUILDs to its predecessor. The narrower selected command reached all six first BUILDs and passed the no-pie and search-hint scripts. [Requested answer and constructor](../../theory/ElfTheory/CacheBuild.lean) · [Common writer](../../editor/Editor/ResolutionRegister.lean) · [Complete suite](../../theory/tests/upstream-suite.json)

The pinned C++ path setter prepared two note carriers in the same upstream executable for which the selected Lean setter prepared one. Either of the two original carriers offered readable space. The earlier singleton search refused that ordinary package. The public constructor can elect either compatible carrier. With both original preparations, print plus SET plus REPLACE plus BUILD produced the same bytes as the corresponding bare edit. The packet resolves the final spelling in the new private directory. On a DSO linked against Nix zlib, both actual ELF readers recovered the same 104-byte packet from seven headers under Lean and ten under upstream. Changing the named section alone and truncating the program note alone distinguished the readers. [Combined flags and provider withdrawal](public-phases.py) · [Live note and package version](package-observation.py)

The complete selected product grew from 5,716 to 5,952 lines. The original resource theorem establishes installation of the physical packet and retention of enrolled bytes. The first-publication theorem still assumes the actual edit succeeds. Its resulting note equation does not prove that the named input list passed to the filesystem resolver equals the separate three-reader agreement witness. An exact repeat has an original-only identity law. A completely parsed alignment-eight original can also require incompatible named and runtime descriptor windows. The two-window compatibility law captures that obstruction independently of file placement. [Proofs and their premises](../../theory/ElfTheory/CacheBuild.lean) · [Constructive overlap criterion](record-append.md)

The singleton experiment remains reproducible on the enlarged selected import graph. Its linker now supplies the resolver object only if the selected executable's response file omits it. On the new graph the comparison native is `63539671051f023be8101e1f3d2ee28a43f0034e2b270ef359f6477b87f70d50` and the original measured research native is `31fb9c802076d934c2c7fa825b1b66254e1b07bb91be20ad2f75d9767b718ee2`. Both gave the recorded first-BUILD outcomes. [Replay](tail-replay.py)
