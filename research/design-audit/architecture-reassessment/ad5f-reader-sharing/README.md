# Selected ad5f typed/class reader sharing review

Decision: **do not replace either parser with the other, and do not introduce another shared DYNAMIC scanner now**. No production change or retirement is proposed. The useful common boundary is a complete, zero-padded, endian/width-indexed raw scalar or fixed-row interpretation; typed UInt/wrapper construction and class-level field projection can refine it. Sharing active DYNAMIC vectors is already a semantic quotient, and cannot substitute for the lossless typed row codec.

The selected product is `ad5f4ea96c8679ba6a978bda009c366d1b708d87`. `Compare.lean` was actually elaborated/run against the immutable selected tier supplied by the prefix-family owner. All 14 relevant project source files matched the selected Git tree; primary artifact hashes are recorded. No product/native build ran. This is an executable architecture discriminator, not a new all-input theorem or a whole compiler-binding audit.

## Actual consumer counterexamples

The inline 400-byte synthetic ELF64LE passes **actual `Parser.parse`**, `ClassView.view`, and `View.dynamicStrings` (the decoded dependency is `libc.so.6`). Its typed `.dynamic` decoder yields `[(1,1),(0,0)]`; actual `Format.rows` yields `.ok [(1,1)]`. Changing only the terminal NULL value to 99 still passes typed parse and leaves class roles equal, but the typed decoded row is now `(0,99)`. Therefore active-row equality cannot determine the typed lossless value/encoding. A common fold needs a residual terminal row/value or separate result policy; aliases/word retention cannot be inferred from the active vector.

On a bounded unterminated one-row table, typed `decodeDynamic` returns the row; default `Format.rows` refuses `unterminated dynamic table`. The real public dependency-listing consumer `View.printedNeeded` deliberately passes `requireTerminator=false`, so the same class scanner accepts it. An empty extent likewise gives typed `#[]` versus the default class error. These are component-contract distinctions: top-level typed `parse` separately validates termination, so pure decoder acceptance is not parser validity.

The **genuine upstream 7,328-byte i386 no-rpath fixture** (`2b4b49d3:tests/no-rpath-prebuild/no-rpath-i386`) returns typed `ParseError.not64Bit`, while the actual class view succeeds and `View.printedNeeded` returns `libc.so.6`. The two paths have materially different public format coverage. These are reader controls, not new guest/load or setter claims.

Both scalar primitives zero-pad out-of-range bytes: a one-byte buffer `[1]` reads as 1 under `Reader.readU32` and little-endian `Format.read ... 4`. Thus bounds checking should remain above the shared raw scalar, rather than silently changing it into a checked decoder. ELF64 still contains 32-bit fields, and ELF32 ProgramHeader/Symbol field order differs from ELF64; selecting the format word width for every field would be wrong.

## What could actually be shared, and what stays

The smallest lawful target is one low-level byte-significance fold, parameterized by byte order and explicit field width. `Reader.readU16/U32/U64` become UInt wrappers over its bounded Nat/BitVec result; `Format.read` delegates directly. The existing typed and class error/selection layers remain. Fixed record declarations could then share the same field descriptors. This should be attempted only with a real deletion of both old scalar/proof paths and a matched public source-reverse cost. It is **not** a claim that such a migration is implemented or smaller today.

The present source overlap is too small to justify an independent generic scanner campaign: `decodeDynamicLoop` plus its wrapper is 18 lines, while the class scan also performs extent/divisibility/terminator checks and returns a different value. A shared fold needs two adapters and leaves all fixed-layout schemas, typed validity, string interpretation and role selection intact. No transitive module can presently be retired by replacing those scans alone.

Do not turn `Reader` into an import of all `ClassView`: it would pull class/schema/name/path policy into a primitive serializer and its generated proofs. If a scalar extraction is funded, place it below **both** current front ends. No new mathlib dependency is warranted. Pinned core UInt already wraps BitVec; bounded word arithmetic and `ofNat` truncation are available, but neither proves ELF root selection nor reader error policy. Existing research `Schema.interpret`/raw row equivalences retain every bit and suit codecs; the ELF semantic result has many physical representatives and instead requires a partial right inverse plus source resources.

## Existing comparisons and honest cost

Exact selected **project-source** import census (SDK/meta Lean and external Cli excluded; no claim of full compiler-facet census):

| Root | Modules | Physical | Nonblank | Project edges |
|---|---:|---:|---:|---:|
| Parser | 12 | 5,456 | 4,818 | 33 |
| ClassView | 4 | 1,555 | 1,358 | 3 |
| Both | 14 | 5,803 | 5,113 | 35 |
| Actual Main | 140 | 31,656 | 28,375 | 330 |

The 1,218-line `SchemaDSL` and 836-line `ByteLevel` are shared generation/proof infrastructure used by multiple records, not dead duplication removable by changing one dynamic scan. Reader is 55 lines, ClassView 304, Schemas 617, Parser 237. The exact graph and every module list are in `cost.json`. Production cost delta and source retirement from this review: **zero**. The control/replay/receipt are separate charged audit artifacts, not new production imports.

Prior decisions were consulted rather than restarted: `fresh-election/shared-program-schema` b922e39f already drove the real writer from the class program schema, proved exact bytes, and grew runtime Main by 30 physical lines (89/25,937 vs88/25,907), while retaining the old writer as reference. Its generic proof134 + emitted adapter24 + reused overlay136 lines were separately charged. `denotation/comparison/schema-focus` cost433 vs285 (+148) for two real clients; `growth-map-design/implementation/schema-ablation` cost531 vs155 for its broader inverse closure. `schema-readback-ablation` saved7 lines using an already imported theorem and retired no modules. These do not prove impossibility; they rule out claiming the same generic import as a new concision win.

Maintenance consequence: preserve the two current format/validation contracts, decline a whole-parser or active-row unification, and require a matched actual common-scalar deletion before funding another broad schema rewrite. This narrows the proposed maintenance change to its real duplicated byte interpretation and preserves existing ELF32/BE support and typed roundtrips.

Replay uses an existing exact selected VM tier and the pinned SDK; it creates one auto-cleaned temporary leaf and does not rebuild product modules. Original temporary source/test/input scratch and donor leases were released after sealing.

The two retained audit code files are27+27=54 physical lines, outside production. The exact underlying `lean --run` invocation passed; the packaged Python wrapper was not separately rerun after the donor lease was released. No fresh full-build or wrapper-execution claim is made.
