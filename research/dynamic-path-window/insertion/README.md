# Executable meaning for no-spare ELF path insertion

The original AArch64 shared object has 25 live DYNAMIC entries and a terminator. Its program and section headers each describe 416 bytes. Setting RUNPATH to `/example` needs 26 live entries plus a terminator. Immediately following the old array is a 64-byte allocated payload that the caller elects to retain. The Lean construction inserts the path, rehomes DYNAMIC, and can subsequently remove the path and shrink DYNAMIC. Each of the three files occupies 71,216 bytes. [Original source, request and upstream revision](../backing/selection/association/original-no-spare.json), [input and output observations](observations.json).

The public writer now measures how much of the new table can fit inside the existing writable and RELRO mapping. A partial-fit control needs 208 bytes of backward growth for a 432-byte table. The arithmetic follows from the same protection boundaries read by the public interpreter. [Derivation, counterexamples and emitted-header proof](placement/README.md).

The source-qualified insertion theorem now computes an output and proves that interpreting the output’s ordered dynamic entries gives the path transformation of the input’s ordered entries. The theorem uses one interpreter on both byte buffers. Its applicability refers to the input, request, available space, and compatibility of source patch sites. It covers external and interior placement in the elected profile. The full checked caller also observes section and loader context, symbol and version referents, and alignment. [Executable interpretation](placement/RuntimeEntryMeaning.lean) · [Construction theorem](placement/SourceInsertionMeaning.lean) · [Source conditions and counterexamples](placement/README.md#what-the-runtime-path-observer-consumes).

## The design equation

The executable function `meaning boundary watch` interprets one file. Its result contains ordered dynamic entries, version needs and definitions, a validated GNU lookup view, file size, and the elected linking and loading observations. The path action updates just the ordered entries of this value. The public operation computes bytes, reads them using the same Boundary interpreter, and certifies this equation on the actual results.

```text
emittedView = applyRequest request sourceView
```

The GNU interpreter works on one selected table at a time. It verifies the table against the selected symbols and returns a value together with a proof that evaluating a query on it agrees with both real GNU lookup functions. This holds for every byte-string query and every eligibility predicate on the elected symbol view. That view keeps symbol occurrence, name and residual fields and interprets the section ordinal through the actual section's name, kind, address, flags and size. Special indices have their own encoding. A raw-ordinal consumer can distinguish upstream, which changed ordinal 11 to 7 for an eligible symbol. Zeroing the original table’s bloom word leaves its geometry intact but makes the public operation reject it as invalid. [One-file interpretation and query theorem](GNURoleQuery.lean), [ELF view, request action and certified construction](CheckedGapInsertion.lean), [raw-ordinal and invalid-role controls](GNURoleReplay.lean).

The composed caller elects the watch once on the original source. The new DYNAMIC has a different neighbor. Electing a fresh watch on the intermediate file fails, including through the standalone remove command on that input. Carrying the original watch lets both steps use the same effect. The ordered inverse follows from prepending a path to a path-free list and then removing it. The proof composes the two actual effects. [Inverse law](InsertionInverse.lean), [checked composition](CheckedGapInsertion.lean).

## What can be proved before writing

| Result | What it establishes |
| --- | --- |
| Source resources for fully external placement | The external writer returns a buffer from source-qualified headers, section and GOT sites, path absence, compatible old pool bytes, two available gaps and finite field bounds. No premise refers to emitted bytes or a future check. |
| Retained file bytes for fully external placement | For any elected union of source program-file spans, scalar writes may overlap retained bytes if they write the same value. The actual constructed output agrees at those bytes. A corollary applies this to an extent obtained from the actual source LOAD mapping. |
| Aligned interior or external placement | Source placement conditions give actual raw construction and a same-size file. Equal-value overlap can preserve a designated byte even in a newly used part of the writable LOAD. [Construction](GapInsertionSuccess.lean) · [Byte frame](placement/PlacementFrame.lean) |
| Actual structural interpretation | Finite source checks imply that the same output decodes to the original ELF header, ordered PHT rows interpreted from scalar edits and an ordered named SHT retaining seven fields per row. [Joined theorem](placement/StructuralReadback.lean) |
| On success of the public checked operation | Both actual Boundaries read successfully and emitted interpretation equals the requested source-view update. The round trip restores the original ordered entries under the original watch. |
| Open implication | Source conditions sufficient for the whole public call must also establish target selector and reader success, including code, linking, page, version and query observations. Equality at a source file offset alone cannot identify the target referent. |

The writer uses a zero range after the RX LOAD for the enlarged pool. On the original fixture the enlarged DYNAMIC sits immediately before the old RW LOAD. The public policy also uses a qualified prefix inside the existing mapping and extends RW and GNU_RELRO by the remaining aligned demand. Both old ends stay fixed. The shared DYNAMIC constructor emits the actual residual terminator. The policy preserves the old pool prefix and budgets appended text even when that text is already present. Setting the path to the existing NEEDED text `shared` grows the pool from 107 to 114 bytes. Another packing policy could reuse it. The interval test proves disjointness by the absence of a shared byte, including empty sections whose coordinates lie inside a proposed gap. [Writer](GapInsertion.lean), [source-success and mapped-byte theorems](GapInsertionSuccess.lean), [source qualification probe](GapSourceQualify.lean).

## What the original file rules out

Suppose the source and target have the same byte order, PHT link address and full elected RX bytes. If the table is actually visible at that address through the first three rows (or all target rows if shorter), those decoded rows must agree. The source starts with two non-DYNAMIC rows and then the tight DYNAMIC header. A shorter table cannot select a DYNAMIC there. A longer one still selects an extent too small for the extra entry and its terminator. Physical PHT offset and target header count are free in this proof. Lean's `vcgen` obtains the capacity bound from the actual Except-valued DYNAMIC traversal. It is used here to prove a necessary condition on successful reads. [Page obstruction](InsertionCapacity.lean), [decoded prefix](ProgramBytePrefix.lean), [WP and terminal capacity](TightInsertionObstruction.lean).

| Same original source and request | Upstream master | Earlier three-root layout | Corrected two-gap layout |
| --- | ---: | ---: | ---: |
| File size | 133649 | 131636 | 71216 |
| Selected PHT address at 4, 16 and 64 KiB | 64 | 196608 | 64 |
| All elected RX bytes retained | no | no | no |
| Allocated executable section addresses and bytes retained | yes | yes | yes |
| Named static _DYNAMIC and named .got first word denote DYNAMIC | no | yes | yes |
| Whole DYNAMIC inside nominal RELRO | no | no | yes |
| Whole DYNAMIC inside rounded RELRO at all three sizes | no | yes | yes |
| Role-sensitive GNU queries agree | yes | yes | yes |

The context checks file-backed writable DYNAMIC before sealing, nominal and page-rounded RELRO coverage, and full PHT visibility on each file. It reads the named .got first word through both its section and its mapped address. On the fixture DT_PLTGOT selects a different word. Seven DYNAMIC value cells are candidates for conditional adjustment in the pinned glibc implementation. The three page checks calculate static intervals at aligned load bias. [ELF observers](InsertionViews.lean), [actual linking and protection context](InsertionContext.lean), [glibc adjustment](https://github.com/bminor/glibc/blob/ef321e23c20eebc6d6fb4044425c00e6df27b05f/elf/get-dynamic-info.h), [glibc sealing](https://github.com/bminor/glibc/blob/ef321e23c20eebc6d6fb4044425c00e6df27b05f/elf/dl-reloc.c).

## Counterexamples that changed the design

- The first same-size output passed GNU, path and DYNAMIC-root checks but left static symbol 4 at 752 while its .dynstr moved to 1728. The corrected writer follows the numeric owner of each moved section. This profile qualifies unique, zero-displacement local section symbols. The output differs from the failed candidate in the string-table symbol value. [Actual symbol readers](../PathWindowEdit.lean), [ELF symbol values](https://gabi.xinuos.com/elf/05-symtab.html).
- Making the original adjacent payload the named GOT leaves the source resources sufficient for raw success. The checked writer rejects because changing the root changes the first word of that payload. An overlapping byte at file offset 65410 has the same required value and passes the byte-level condition. A separate candidate retains the watch bytes and assigns the named GOT role to other storage. The same public certifier accepts it. A caller that retains the GOT address or section identity would distinguish these layouts. [Control generator](make-conflict.py), [pair check](CheckInsertionPair.lean), [source and output observations](observations.json).
- Giving an allocated executable section the first program header as its bytes leaves the main watch unchanged. The public operation rejects because changing RX LOAD sizes now changes declared code. Moving only the .text file offset by one independently makes section and LOAD code disagree. [Code reader](InsertionViews.lean), [consumer comparisons](CompareGapEffect.lean).
- The round trip gives 25 → 26 → 25 live rows and 416 → 432 → 416 DYNAMIC bytes. Its final root address is 130096 instead of the original 130528. The unused string `/example` remains at file offset 1835. On the same intermediate file, upstream `--shrink-rpath` in an environment without /example produces a **present empty RUNPATH** with 26 rows, whereas removal produces no path tag. Bytes scanned by package tooling are a distinct observable. [Measured outputs](observations.json), [upstream path decisions and scrubbing](https://github.com/NixOS/patchelf/blob/2b4b49d36b62690860414dd127f567be4f1f3208/src/patchelf.cc#L1725-L1930).

## Costs and reproduction

In the earlier fully external checkpoint the controlled import change reduced the same public CLI's transitive source from 14,227 to 13,144 physical Lean lines by dropping twelve unrelated modules. Moving to the one-file denotation then brings that cone to 13,146 lines. The checked operation and GNU module together change from 207 to 209 lines. A first attempt kept the pairwise GNU proof and added a view on top, growing those two modules to 264 lines. The selected version derives agreement from one-file query semantics. The stronger physical frame proof expands the proof module from 159 to 273 lines. These figures include erased proofs. They establish neither production code retirement nor whole-port concision. [Import comparison](import-comparison.json), [design comparison](design-comparison.json).

Extract [the source bundle](reproduction.tar.gz), enter its directory and run the following with the pinned Lean 4.36.0-rc2 SDK and matching mathlib checkout with its dependencies installed.

```sh
python3 build.py --lake /path/to/lean-sdk/bin/lake --mathlib /path/to/mathlib4 --jobs 3 --replay
```

The structural baseline at `362464e` contains 169 modules and 7,299 audited declarations. The complete selection grew by 1,447 physical Lean lines. This includes comparison and diagnostic modules as well as enlarged proofs. The same 111-module CLI grew by 8 physical lines to 13,266. The structural theorem covers the emitted header, program rows and named section table. The ordered-entry successor proves actual LOAD selection for the DYNAMIC and string-pool reads. The remaining public implication includes symbol and version referents, protection, and other elected views. Whole-port concision, production migration and upstream command parity remain open. [Complete source and compilation evidence](reproduction.json) · [Independent controls](placement/source-observations.json).
