# patchelf (Lean 4 port) — architectural model

## Current design

`View.worldValues` reads the current program headers and enumerates the chosen page sizes and ordered LOAD layers. Each consumer supplies its own observation. Object initializers are read once per page, GNU version requirements once per elected program-table origin, and the interpreter by its mapped name. This preserves the independent conditions under which each read can succeed. [Shared reader](Patchelf/Elf/ClassCacheNotes.lean)

A MIPS debugger request observes an active DT_DEBUG entry before the first DT_NULL. Inserting a row also moves any slot-relative debugger entry. Its retained value is the address obtained from the row address and its encoded displacement. The writer reuses the existing row-placement operation. When the declared table has a single terminator, it can enlarge the section and segment into an adjacent zero row after checking the declared LOAD, page mappings, and independent reads of the changed fields. [Rows](Patchelf/Elf/ClassDynamicRows.lean) · [Source observations and placement](Patchelf/Elf/ClassPathSlot.lean)

When a layout appends displaced sections, each file-backed section either keeps its original interval or lies in the new append interval. The three growth strategies reuse that fact to show that the ELF header, program table, and section table stay clear of section payloads. Each strategy supplies its own placement bounds. [Shared proof](Patchelf/Elf/GrowEOF.lean)

A decoded program header, section header, dynamic entry or symbol occupies a fixed-width row in its encoded table. A complete table image and an existing ordinal imply that the selected row lies in the actual bytes. The four decoders use this same support fact and apply their own field interpretations. [Table roundtrip laws](Patchelf/Elf/ByteRoundtrip.lean)

For interpreter edits the section stores the counted operand, the first PT_INTERP gives Linux a file pathname, and the registered glibc loader name comes from the program table and bytes in mapped memory. The ordinary flag entry computes candidate bytes, then reopens those consumers. In the grouped path operation, the intermediate file feeds the next operation in memory before publication. Its concrete file layout can differ with allocation order. Source-sufficient proofs for complete edits range over restricted input families. The ongoing proof and the placement alternatives are described by `git show audit/lean-rebased-upstream:research/denotational-design-review.md`.

This document describes the **structure** of the Lean rewrite — how the
ELF specification is modeled, how operations compose, and what the
verification surface looks like. For *what is currently done vs. not
done*, see [`STATUS.md`](STATUS.md). For forward work,
[`research/ROADMAP.md`](../research/ROADMAP.md). For a full inventory of
every theorem/definition by file, [`INVENTORY.md`](INVENTORY.md).

---

## Command interpretation

The executable accepts upstream-style flags. A leading registered subcommand
selects the port's legacy interface. Thus a file named `print-rpath` can be
addressed as `./print-rpath`. The parser collects one request for every input
file. The executor applies it to each file in positional order. Every mutating
stage supplies its actual byte result to the parser for the next stage. A
failure leaves the current input untouched until the final file write. Earlier
files in a multi-file call can already have been updated. [Native parser and
execution order](../src/patchelf.cc#L2982), [Lean entry point](Patchelf/Main.lean),
[flag parser](Patchelf/CLI/FlagArgs.lean), [executor](Patchelf/CLI/Flags.lean).

| Request | Current interpretation and boundary |
| --- | --- |
| `--print-interpreter`, `--set-interpreter`, `--interpreter` | Prints before setting. An empty requested interpreter leaves the input untouched. The class-selected flag reader covers both classes and byte orders. The legacy subcommand codec uses ELF64 little endian. |
| `--print-os-abi`, `--set-os-abi` | Recognizes upstream ABI names and aliases, prints the pre-edit value, and updates the header byte. |
| `--print-soname`, `--set-soname` | Applies to ET_DYN. An absent or empty name prints zero lines. |
| `--print-rpath`, `--shrink-rpath`, `--remove-rpath`, `--set-rpath`, `--add-rpath` | A named NOBITS dynamic section makes all path queries and edits silent. Setting an absent path to empty is a no-op. Prints before updating. Shrink takes priority over remove, which takes priority over set or add. Set and add together are an argument error. `--allowed-rpath-prefixes` and `--force-rpath` feed the path operation. The production writer handles exclusive storage, shared references and capacity within its supported profile. |
| `--print-execstack`, `--clear-execstack`, `--set-execstack` | Print suppresses edits. Clear has priority over set. Changes only the PF_X bit of the first selected stack record. If GNU_STACK is missing, reuse a PT_NULL or grow the actual program table. A compact gap extends one permission-compatible LOAD within its already mapped page. Otherwise a new LOAD backs an EOF table at the image-base-relative address. The append policy budgets the greater of 4 MiB, input length and twice the requested page size. |
| `--print-needed`, `--remove-needed`, `--replace-needed`, `--add-needed` | Prints ordered occurrences, removes, simultaneously substitutes source names in NEEDED and GNU version owners through the runtime and numeric section-linked pools, then prepends the sorted set of additions. Matching dependency mutations and changed linked version filenames invalidate the persistent resolution cache; a suffix-only dependency replacement can retain it. The stored-index writer proves an ordered dual-view name and version-auxiliary effect from source byte resources. An allocating replacement is read back against the same effect. Files without PT_DYNAMIC use their numeric section links. |
| `--clear-symbol-version`, `--no-default-lib`, `--add-debug-tag` | Run after NEEDED operations. Updates select the symbol’s version word or the first FLAGS_1 row. The ELF64LE rewrite prepends missing DEBUG and FLAGS_1 rows. |
| `--rename-dynamic-symbols` | Applies the map simultaneously and relocates indices using the GNU permutation. Rebuilds SysV chains for the final order. Successful name-map tests exercise the native loader. [Implementation](Patchelf/CLI/Maps.lean), [regression](tests/cases/58-cli-flag-maps.sh). |
| `--build-resolution-cache` | Builds the persistent `.note.nixos.ldcache` note from selected path and ordered dependency occurrences using the filesystem. An identical existing descriptor is unchanged; a stale descriptor fails before publication. Runs after dependency edits and before dynamic-symbol renaming. ELF64 little endian and explicit placement resources are required. |
| `--no-sort`, `--no-clobber-old-sections` | This production stack insertion preserves the order of all pre-existing PHT and SHT records, including with `--no-sort`. Native default rewrites may sort PHDR first and other program records by physical address, and section records by file offset. Raw ordinal observations can therefore differ when both outputs execute correctly. No-clobber carries retired file ranges across operation stages. Active output records take priority at overlaps, and exclusive path bytes retain the writer’s scrubbing. Ambiguous section matches and unreconstructible retired DYNAMIC arrangements yield an error. [Implementation](Patchelf/CLI/OldSections.lean), [multi-stage native controls](tests/cases/57-cli-old-sections.sh). |
| `--page-size`, `--output`, `--debug`, `--help`, `-h`, `--version` | Page size is a production layout input. A named output requires one input and copies unchanged bytes as well. On POSIX a newly created output gets execute permissions subject to umask. Preexisting output permissions survive. Debug details are specific to this implementation. |

The cache operation is implemented by the [filesystem resolver](Patchelf/Elf/ResolutionCacheIO.lean)
and [note construction/removal](Patchelf/Elf/ResolutionCache.lean), with a small
POSIX `access(2)` shim. Path changes and removal invalidate and scrub a stale
cache; unchanged present path text and tag-only conversion retain it. The resolver
retains duplicate dependency/path occurrences and distinguishes exact candidates
from search hints. Placement restrictions and unsupported section-index consumers
are explicit in the [production cache scope and evidence](../research/production-resolution-cache/README.md).
The [differential flag controls](tests/cases/59-cli-resolution-cache.sh) and
[legacy invalidation controls](tests/cases/60-cli-cache-legacy.sh) exercise the
actual executable. These checks do not establish full loader equivalence or a
useful-source construction theorem.

Upstream's path flags distinguish the last RPATH and last RUNPATH. When
both exist, changing an exclusive RUNPATH to a shorter string leaves the
distinct RPATH occurrence alone. Growing the string can update both. With
`--force-rpath`, converting an earlier RUNPATH may expose a later RPATH
as the next print result. The source string-sharing observation decides
which occurrences receive a new value. Permission to overwrite the old
storage also depends on the actual program and section readers. A short
replacement can preserve a linked version filename while matching upstream’s
ordered path results. On the version-only alias fixture, native 2b4b49d
changes that filename from `selected-long` to `s`. [Selected
rows](Patchelf/CLI/PathRows.lean), [native controls](tests/cases/60-cli-path-occurrences.sh).

For GNU_STACK insertion with no spare slot, the output ELF header designates the
new table. Its covering LOAD maps the full byte range at the common image-base
displacement with the original table's access rights. Compact candidates must
avoid all declared source ranges and use zero padding. The EOF family places
the table after every source LOAD's rounded memory and keeps an application
trailer at the end. These are sufficient resources for two placement policies.
The Linux fixture reads the table through `AT_PHDR` and `dl_iterate_phdr`,
compares it against file bytes, and reads actual permissions from
`/proc/self/maps`. Sealing compact candidates forces a separate LOAD.
[Implementation](Patchelf/Elf/StackPlacement.lean), [shared placement
conditions](Patchelf/Elf/ProgramTablePlacement.lean), [runtime and ordinal
controls](tests/cases/stack-program-table.sh).

Both CLIs print and edit the first GNU_STACK occurrence. On the duplicate
stack control, setting that first row makes both CLIs print `X`. The running
Linux process still has a non-executable stack because its last stack row
lacks PF_X. For insertion with a spare PT_NULL, the Lean writer can reuse its
ordinal. Upstream 2b4b49d initializes `nullhdr` to the unsigned sentinel and
tests `!nullhdr`, so it grows the table even when a spare exists. The control
measures both table counts. [Upstream selector and spare test](../src/patchelf.cc#L2837),
[GNU_STACK observations](tests/cases/stack-program-table.sh).

The compatibility tests compare actual stdout, file bytes and native execution
where appropriate. A successful validator alone does not establish runtime
layout safety. The port currently accepts UTF-8 argument strings, including
untrimmed contents of value files selected by upstream's `resolveArgument`.
Input filenames, replacement pairs, allowed prefixes and rename map filenames
are literal operands. [Parser and driver regressions](tests/cases/56-cli-flag-driver.sh).

## ELF class and byte order

The flag entry interprets ELF32 and ELF64 in either byte order through the
same field-width declarations. The program-header flags field, for example,
follows the memory size in ELF32 and precedes the file offset in ELF64. Each
read and write locates its field by name. Scalar writes check fit in the
declared width. The named-section dynamic reader and the runtime reader share
the same DYNAMIC-row and string-table interpretations. The runtime reader
starts at PT_DYNAMIC and maps DT_STRTAB through PT_LOAD. [Production
schemas](Patchelf/Elf/ClassView.lean), [runtime
interpretation](Patchelf/Elf/ClassPlacement.lean), [gABI program
headers](https://gabi.xinuos.com/elf/07-pheader.html#program-header-entry),
[gABI dynamic linking](https://gabi.xinuos.com/elf/08-dynamic.html#dynamic-section).

For a missing search path, one admitted realization keeps the DYNAMIC table
in place. It requires two terminating zero rows, keeps the pool indices,
appends the requested string, and transports section-symbol values for
relocated storage. The pool's source LOAD must allow reads, forbid writes,
and have no zero-fill suffix. The extension must fit before another selected
LOAD's rounded address window. A file gap can supply the bytes. If a gap
does not suffice, a bounded, alignment-preserving insertion transports later
file coordinates and preserves the trailing bytes, including data outside
ELF sections. The same allocation may house an enlarged interpreter. These
requirements describe this placement family. The operation reinterprets the
emitted DYNAMIC strings through both consumers and checks the elected
interpreter before publication. [Construction and source
conditions](Patchelf/Elf/ClassPlacement.lean), [independent emitted-byte
and native tests](tests/cases/60-class-path-placement.sh).

An existing path can reuse its storage when the known consumers select that
occurrence exclusively and the new text fits. The scan includes physical
DYNAMIC slots beyond DT_NULL, linked symbol names, full-path aliases, and
suffixes. Unknown linked users and version references gate this class-generic
replacement. The existing ELF64LE writer supports additional shapes. The
PowerPC64-specific DT_PPC64_OPT is a numeric flag word. Shrink compares the
two machine signatures in the same byte order when probing dependency files.
[Slot interpretation](Patchelf/Elf/ClassPathSlot.lean), [PowerPC64 ABI
§4.2.2](https://ftp.libre-soc.org/leabi-20200625.pdf),
[opposite-endian and alias controls](tests/cases/61-class-path-slot.sh).

For `--no-default-lib`, the requested flag word is the first active
`DT_FLAGS_1` value (zero if absent) ORed with 0x800. The ELF32 and
big-endian realization edits the named value in file byte order. A missing
tag occupies the old terminator if another zero terminator follows it.
Existing rows retain their positions, including processor-specific entries
whose values can depend on their slot. The section and LOAD-backed runtime
table must designate the same bytes. Unrelated overlapping records and
insufficient space refuse the write. On a little-endian host upstream
2b4b49d instead sets bit 19 on ELF32BE and bit 51 on ELF64BE, even when
bit 11 was already set. Fresh GCC ILP32 and LP64 DSOs distinguish all three
cases (absent, existing, already set).
[Wire implementation](Patchelf/Elf/ClassDynamicFlags.lean),
[compiler and byte controls](tests/cases/class-no-default-lib.sh),
[upstream operation](https://github.com/NixOS/patchelf/blob/2b4b49d36b62690860414dd127f567be4f1f3208/src/patchelf.cc#L2214-L2248),
[ELF flag value](https://github.com/NixOS/patchelf/blob/2b4b49d36b62690860414dd127f567be4f1f3208/src/elf.h#L1005).

The production counterpart of the research FormatSpec declarations uses
ByteArray on the pinned production SDK. The research Buffer/Mathlib
round-trip and execstack theorems have a different carrier. Current production
evidence consists of checked executions, independent wire observations and
native execution on the host. The sixteen archived architectures supply
cross-format replay evidence. Full source-to-success certification, other
placements, opaque external file-coordinate references and target-platform
execution of every foreign binary remain open. The legacy subcommand codec
continues to use ELF64LE. [Four-format observation
controls](tests/cases/59-class-endian.sh), [upstream architecture
scripts](../tests/no-rpath-prebuild.sh), [upstream endian
script](../tests/endianness.sh).

## The three-layer model

The ELF specification is not a single Lean type. It is a **three-layer
stack** of refinements connected by total functions and machine-checked
roundtrip theorems.

```mermaid
flowchart TB
  subgraph L3["Layer 3 — Typed section algebra (the edit surface)"]
    direction LR
    VEF["ValidElfFile<br/>{ header, phdrs, dynstr, dynsym?, dynamic?, … }"]
    SS["StringSection<br/>(NoNullBytes + null-terminated)"]
    DS["DynamicSection ds<br/>needed/rpath/runpath/soname : Fin ds.size"]
    SY["SymbolSection ds<br/>TypedSymbol.st_name : Fin ds.size"]
    VEF --- SS
    VEF --- DS
    VEF --- SY
  end
  subgraph L2["Layer 2 — Pure IR (the structural model)"]
    direction LR
    EF["ElfFile<br/>{ header, phdrs, sections }"]
    SC["SectionContent<br/>raw ∣ strtab ∣ dynamic ∣ dynsym ∣ versym ∣ nobits"]
    VAL["IsValid → IsLoadable → IsFullyValid → EncodePreconditions"]
    EF --- SC
    EF --- VAL
  end
  subgraph L1["Layer 1 — Wire format (the ground truth)"]
    direction LR
    BA["ByteArray"]
    PRIM["readU/writeU + splice + extract<br/>+ algebraic identities"]
    DSL["elf_schema DSL<br/>emits .write / .decode / roundtrip lemmas"]
    BW["ByteWidth α<br/>uniform-width writers/readers"]
    BA --- PRIM
    PRIM --- DSL
    PRIM --- BW
  end
  L3 -- "Adapter.toElfFile / ofElfFile" --> L2
  L2 -- "encode / parse" --> L1
```

Each layer is **strictly more typed** than the one beneath. Cross-layer
movement is by total functions with proven roundtrip properties; there
are no escape hatches and no `sorry`.

### Layer 1 — Wire format

The ground truth is `ByteArray`. We don't redefine ELF; we *encode*
into and *decode* out of it. The codec layer is built bottom-up:

| File | What it provides |
|---|---|
| `Reader.lean`, `Writer.lean` | `readU{8,16,32,64}` / `writeU{8,16,32,64}` (little-endian) |
| `Splice.lean` | `splice` (in-place region write), `splice_*_disjoint`, `splice_*_inside` |
| `ByteLevel.lean` | Read-after-write identities: `readU64_writeU64`, `writeU64_readU64_extract`, `readU32_writeArray`, …; `ByteWidth α` bundle (uniform-width writer/reader/extract identity) |
| `Serialize.lean` | `writeArray` + uniform-width size lemma |
| `Decode.lean` | `buildArray`, `decodeChain`, `decodeStringTable`, `decodeVersym`, `decodeSysVHash`, `decodeGnuHash` |
| `SchemaDSL.lean` | The `elf_schema` command elaborator |
| `Schemas.lean` | DSL invocations for `ElfIdent`, `ElfHeader`, `ProgramHeader`, `SectionHeader`, `DynEntry`, `Symbol`, `Vernaux` |

The schema DSL is what pins down the **Linux + glibc ELF64 binary
layout** — field offsets, widths, endianness, enum encodings (OsAbi,
DynTag) — once per struct, machine-verified bidirectionally. Per
schema invocation it auto-emits:

- `T.write : T → ByteArray`
- `T.decode : ByteArray → Nat → T`
- `T_decode_write : T.decode (T.write t) 0 _ = t`
- `T_write_decodeT_extract : extract-form reverse roundtrip` (e.g. `DynEntry_write_decodeDynEntry_extract`)
- A `ByteWidth T` bundle (when fixed-width)

`ByteRoundtrip.lean` lifts these per-struct facts into the master
encoder/parser roundtrip — see Layer 2.

### Layer 2 — Pure IR

The *structural* model: an ELF file is a header + array of program
headers + array of sections.

```lean
structure ElfFile where
  header   : ElfHeader
  phdrs    : Array ProgramHeader
  sections : Array Section          -- shdr + SectionContent
```

`SectionContent` is an ADT with six cases (`raw | strtab | dynamic |
dynsym | versym | nobits`). There is **no `bytes` field on `ElfFile`**
— bytes only exist at the Layer 1 boundary. `parse : ByteArray →
Except ParseError ParsedElf` produces an `ElfFile` bundled with its
`IsValid` witness; `encode : ElfFile → ByteArray` runs the inverse
splice pipeline (see [Encoder pipeline](#encoder-pipeline)).

#### The validity ladder

Validity is a **decidable predicate refinement chain** layered on
`ElfFile`:

```mermaid
flowchart LR
  IV["IsValid<br/>(8 clauses)"]
  IL["IsLoadable<br/>= IsValid + 4 clauses"]
  IFV["IsFullyValid<br/>= IsLoadable + 1 clause"]
  EP["EncodePreconditions<br/>(10 clauses)"]
  IV --> IL --> IFV
  IV -. "+ spliceRegionsDisjoint<br/>+ syncOk<br/>+ identValid<br/>+ sizeFit<br/>+ nullEmpty<br/>+ headerFit/phdrFit/shdrFit" .-> EP
```

| Predicate | Adds |
|---|---|
| `IsValid` | header counts consistent · sections[0] = SHT_NULL · strtabs null-terminated · dynamic well-formed · dynsym names in bounds · types unique · names unique (the type↔content match is now structural — `Section.type` is derived from `content`, and `SectionContent.raw` carries a non-structural-type proof) |
| `IsLoadable` | + sections non-overlapping · PT_INTERP offset agrees · PT_DYNAMIC offset agrees · PT_LOAD vaddr/offset congruent |
| `IsFullyValid` | + DT_* address tags match section offsets / sizes |
| `EncodePreconditions` | 11 decidable clauses including `spliceRegionsDisjoint` (built from the `IntervalDisjoint` primitive over 7 region-pair cases) |

Every predicate has a `Decidable` instance, so they compute. **Two
notes**:

1. `IsLoadable` and `IsFullyValid` are currently *decorative* — they
   are defined but never established by `parse` or preserved by ops.
   See `STATUS.md` for the verification depth gap.
2. `EncodePreconditions` is a sibling bundle, not a strict refinement
   of `IsFullyValid`: it adds `spliceRegionsDisjoint` (which `parse`
   cannot enforce, since spec-valid ELFs may have overlapping
   sections), but doesn't require the DT_* coherence clauses.

#### The master theorem

```lean
theorem parse_encode_roundtrip
    (e : ParsedElf) (hPre : EncodePreconditions e.elf) :
    parse (encode e.elf) = .ok e
```

(`Patchelf.Elf.ByteRoundtrip:2327`). What it actually buys: a
**codec-asymmetry guard** for encoder/parser refactors. It rules out
the silent bug class where the encoder writes pattern A, the parser
reads pattern B, A ≠ B, and the round-trip cancels in shell tests. It
does *not* catch wire-format / spec divergence (a value the kernel
would reject but our parser accepts). See `STATUS.md`'s "what this
theorem actually buys" section for the adversarial reading.

#### The layout engine

```mermaid
flowchart LR
  EF["ElfFile<br/>(arbitrary, may overlap)"]
  LE["layoutForEncoding"]
  EF2["ElfFile<br/>satisfies spliceRegionsDisjoint"]
  EF -- "if !layoutAlreadyValid e" --> LE --> EF2
  EF -. "if layoutAlreadyValid e" .-> EF2
```

`LayoutEngine.layoutForEncoding_produces_spliceRegionsDisjoint`
(`LayoutEngine.lean:672`) is the structural correctness theorem: under
two parser-derivable preconditions (`section[0].type = SHT_NULL` and
`ehdrSize ≤ phoff.val`), the layout pass's output satisfies all 7 of
`spliceRegionsDisjoint`'s sub-clauses. Proven via the `Placement +
PairDisjoint = LayoutInv` motive (~561 LOC; `subst hSize` trick to
sidestep dependent `getElem` issues).

### Layer 3 — Typed section algebra

This is **the domain of patchelf operations**. Cross-section references
are encoded at the *type level*, so a whole class of bugs (dangling
string offsets, stale DT_STRSZ, symbol → name pointing past dynstr) is
unrepresentable:

```lean
structure ValidElfFile where
  header   : ElfHeader
  phdrs    : Array ProgramHeader
  dynstr   : StringSection                          -- typed null-terminated table
  dynsym   : Option (SymbolSection dynstr)          -- TypedSymbol.st_name : Fin dynstr.size
  dynamic  : Option (DynamicSection dynstr)         -- needed/rpath/runpath/soname : Fin dynstr.size
  versym   : Option …
  verneed  : Option VerneedSection
  sysvHash : Option SysVHashSection
  gnuHash  : Option GnuHashSection
  interp   : Option InterpSection
```

A `DynamicSection ds` doesn't store `Array DynEntry` — it stores
high-level fields:

```lean
structure DynamicSection (ds : StringSection) where
  needed   : Array (Fin ds.size)
  rpath    : Option (Fin ds.size)
  runpath  : Option (Fin ds.size)
  soname   : Option (Fin ds.size)
  flags1   : Option UInt64       -- DT_FLAGS_1 (DF_1_NODEFLIB lives here)
  debug    : Option UInt64       -- DT_DEBUG
```

Encoding to `Array DynEntry` happens at the boundary via
`assembleEntries` (`DynamicEncode.lean:132`), with
`assembleEntries_back?_null` proving DT_NULL termination.
**DT_STRTAB / DT_SYMTAB / DT_HASH / DT_GNU_HASH / DT_VERNEED /
DT_STRSZ are derived at encode time, never stored** — so all 7
byte-layer `dynAddressCoherent` clauses are vacuous in the typed world.

`growDynstr` extends `dynstr` and returns a `SizeLE` proof; every
existing `Fin ds.size` rebases via `rebase` (`StringSection.lean:120`,
`DynamicSection.lean:61`, `SymbolSection.lean:37`).

Why this is "two co-equal sources of truth": the **typed algebra is the
edit surface**; the **byte layer is the layout-pinned reference** for
entries the typed layer doesn't model (DT_RELA/REL/JMPREL addresses,
DT_INIT/FINI, ordering of pre-existing dynamic entries, opaque
section contents). `Adapter.patchDynamicEntries` reads the byte side
positionally to preserve those verbatim while applying typed-side
edits.

---

## The pipeline

Patchelf is a transducer from bytes to bytes through the typed
algebra. The single-op path:

```mermaid
flowchart LR
  B0(["bytes (input)"])
  P[["parse"]]
  PE["ParsedElf<br/>(ElfFile + IsValid)"]
  AOF[["Adapter.ofElfFile"]]
  V0["ValidElfFile"]
  OP[["op"]]
  V1["ValidElfFile"]
  ATF[["Adapter.toElfFile"]]
  EF["ElfFile"]
  E[["encode<br/>(syncDtStrsz → cond. layoutForEncoding → splice)"]]
  B1(["bytes (output)"])

  B0 --> P --> PE --> AOF --> V0 --> OP --> V1 --> ATF --> EF --> E --> B1
```

`encode` runs `syncDtStrszInFile`, conditional `layoutForEncoding`, and
the splice pipeline internally — it isn't the caller's job to set those
up. See [§ Encoder pipeline (zoom-in)](#encoder-pipeline-zoom-in).

**Multi-op invocations re-parse between ops.** The CLI does not
persist a `ValidElfFile` across ops — it runs `parse → ofElfFile →
op → toElfFile → encode → bytes` and feeds the resulting bytes into
the next op. This trades a redundant parse per op for never having to
prove that op composition preserves the `Adapter`'s
template-extraction invariant.

Each op is a `ValidElfFile → ValidElfFile`. The fact that the pipeline
preserves correctness is not per-op work — it's the composition of:

1. `ofElfFile` and `toElfFile` roundtrip preservation
   (`AdapterRoundtrip.lean`).
2. The encoder pipeline reaching `EncodePreconditions` (`syncOk` from
   `syncDtStrszInFile`, `spliceDisjoint` from `layoutForEncoding`, the
   rest from `encodePreconditions_of_parser` + structure).
3. `parse_encode_roundtrip` (the master theorem).

There is **no per-op roundtrip burden**: each op proves only its
*observable* post-condition.

### Encoder pipeline (zoom-in)

```mermaid
flowchart TB
  E["encode e"]
  S1["syncDtStrszInFile<br/>(no-op if .dynamic or .dynstr absent)"]
  S2{"layoutAlreadyValid?"}
  S3["layoutForEncoding<br/>(repack contiguously,<br/>update header.shoff,<br/>update PT_INTERP/PT_DYNAMIC)"]
  S4["Splice pipeline<br/>(zeroBytes + header @ 0<br/>+ phdrs @ phoff<br/>+ shdrs @ shoff<br/>+ each section @ offset)"]
  B(["ByteArray"])
  E --> S1 --> S2
  S2 -- "no" --> S3 --> S4
  S2 -- "yes" --> S4
  S4 --> B
```

The conditional `layoutForEncoding` preserves byte-for-byte stability
for no-growth ops (e.g. `--set-os-abi`). Both `encodeBody` and `encode`
are `@[irreducible]` with `_eq` unfolding lemmas — convergent
recommendation from EverParse / Narcissus / Lean 4 PR #4061.

---

## Op convention

Every op in `Elf/Ops/` ships **three artifacts**:

1. **A typed transformer** `op : ValidElfFile → … → ValidElfFile`,
   usually with a precondition like `(_h : e.dynamic.isSome)`. Heavier
   ops bundle preconditions: `ClearSymbolVersionOk`,
   `RenameDynamicSymbolsOk`.

2. **An `_observable` theorem** stating the post-condition in
   user-facing terms:
   ```lean
   theorem addNeeded_observable :
       (addNeeded e lib h).dynamic.needed contains (lookupOf lib)
   ```
   For ops with the dynstr-growth and dynamic-map shapes (~9 ops:
   `addNeeded`, `addRpathEntry`, set-modes of `Rpath`/`Soname`,
   `replaceNeeded` grow path; and `addDebugTag`, `noDefaultLib`,
   `removeRpath`, `removeNeeded`, remove-modes of `Rpath`/`Soname`),
   the `growDynstrDynamicOp_observable` and `mapDynamicOp_observable`
   combinators in `ObservableCombinators.lean` supply the shared
   skeleton, and each op proves its op-specific `P` predicate inline.
   Header-only, phdr-only, versym, and rename ops (`setOsAbi`,
   `modifyExecstack`, `setInterpreter`, `clearSymbolVersion`,
   `renameDynamicSymbols`, `replaceNeededReuse`) prove their
   observables directly without the combinators.

3. **A `_*_preserved` simp-lemma family** for fields the op leaves
   alone — `setOsAbi_dynstr`, `setOsAbi_phdrs`,
   `setInterpreter_dynamic`, `clearSymbolVersion_header`, etc. These
   are `@[simp]`-tagged so longer op chains compose by `simp`.

**No `_preserves_valid` theorems are needed.** `ValidElfFile` is typed,
not predicate-bundled — the type itself IS the invariant. Compare to
the byte layer's `IsValid`, which would need explicit preservation
proofs.

The 14 ops in `Elf/Ops/`:

| Op | Precondition | Observable focus |
|---|---|---|
| `setOsAbi` | — | `header.ident.osAbi = abi` |
| `modifyExecstack` | — | (preservation simp lemmas only; no positive observable theorem) |
| `addDebugTag` | `dynamic.isSome` | `dynamic.debug.isSome` |
| `noDefaultLib` | `dynamic.isSome` | DF_1_NODEFLIB bit set in `flags1` |
| `addNeeded` | `dynamic.isSome` | needed list contains lib |
| `addRpathEntry` | `dynamic.isSome` | exactly one of rpath/runpath set to path; the other cleared (per `forceRpath`) |
| `modifyRPath` | `dynamic.isSome` | set or clear, both tags |
| `removeRpath` | `dynamic.isSome` | rpath = none ∧ runpath = none |
| `removeNeeded` | `dynamic.isSome` | no surviving `needed[i]` resolves to `lib` in `e.dynstr` |
| `modifySoname` | `dynamic.isSome` | soname = some name ∨ none |
| `replaceNeeded` | `dynamic.isSome` | needed offset rewritten |
| `clearSymbolVersion` | `ClearSymbolVersionOk` (`hasDynsym`, `hasVersym`) | matching versym entries → VER_NDX_GLOBAL |
| `renameDynamicSymbols` | `RenameDynamicSymbolsOk` (`hasDynsym`, `offsetFits` (newName fits in UInt32), `noGnuHash`) | symbol-name observation |
| `setInterpreter` | — | `interp.path = newPath` |

---

## Verification surface

| Layer | Roundtrip kind | Theorem |
|---|---|---|
| L1 → L1 | per-byte read-after-write | `readUN_writeUN`, `writeUN_readUN_extract` (per width) |
| L1 → L1 | per-struct decode-write | `T_decode_write`, `T_write_decode_extract` (DSL-emitted, 7 structs) |
| L1 ↔ L2 | parse∘encode = id | **`parse_encode_roundtrip`** (master theorem) |
| L1 ↔ L2 | layout reaches `spliceRegionsDisjoint` | `layoutForEncoding_produces_spliceRegionsDisjoint` |
| L2 ↔ L3 | adapter preserves observable fields | `roundtrip_header`, `roundtrip_phdrs`, `ofElfFile_*` (8 lemmas) |
| L3 → L3 | per-op observable | `<op>_observable` × 14 ops |

**No `sorry`, no `axiom`** anywhere in the codebase. Pinned by
`lean/AxiomCheck.lean` and the `grep -rn 'sorry\b' Patchelf/`
build check. Axiom dependencies are the standard `[propext,
Classical.choice, Quot.sound]` plus 3 `bv_decide` axioms for the
readU/writeU primitives.

---

## File map

```
Patchelf/Elf/
├── Layer 1 — wire format
│   ├── Reader.lean, Writer.lean, Splice.lean, Serialize.lean
│   ├── ByteLevel.lean              -- read/write identities + ByteWidth
│   ├── Decode.lean                 -- buildArray, decodeChain, …
│   ├── SchemaDSL.lean              -- elf_schema elaborator
│   └── Schemas.lean                -- 7 DSL invocations
│
├── Layer 2 — pure IR
│   ├── Basic.lean                  -- OsAbi, ElfHeader, DynTag, StringTable, …
│   ├── Layout.lean                 -- byte offsets, fixed sizes, ShType/PhType
│   ├── ElfFile.lean                -- ElfFile, SectionContent, IsValid hierarchy
│   ├── SectionOps.lean             -- update helpers + IsValid preservation
│   ├── ParseHeader.lean            -- header parser
│   ├── Parser.lean                 -- parse : ByteArray → Except _ ParsedElf
│   ├── Encoder.lean                -- encode (with @[irreducible])
│   ├── LayoutEngine.lean           -- layoutForEncoding + structural theorem
│   └── ByteRoundtrip.lean          -- master parse_encode_roundtrip
│
├── Layer 3 — typed section algebra
│   ├── StringSection.lean          -- StringSection + Fin offsets + lookup
│   ├── DynamicSection.lean         -- DynamicSection ds
│   ├── SymbolSection.lean          -- SymbolSection ds
│   ├── AuxSections.lean            -- VerneedSection, SysVHashSection, GnuHashSection
│   ├── InterpSection.lean          -- InterpSection
│   ├── ValidElfFile.lean           -- the edit-surface record + growDynstr
│   ├── DynamicParse.lean           -- byte-layer → typed parser
│   ├── DynamicEncode.lean          -- typed → byte-layer assembler (derives coherence tags)
│   ├── DynamicLemmas.lean          -- syncDtStrsz + helpers
│   ├── Adapter.lean                -- ofElfFile / toElfFile bridge
│   ├── AdapterRoundtrip.lean       -- 8 preservation theorems
│   ├── ObservableCombinators.lean  -- growDynstrDynamicOp + mapDynamicOp
│   └── Ops/                        -- 14 mutating ops
│
└── Patchelf.lean, CLI.lean, Main.lean   -- entry points
```

Total: ~13,700 LOC. Largest files: `ByteRoundtrip.lean` (~2,900) and
`SchemaDSL.lean` (~1,200).
