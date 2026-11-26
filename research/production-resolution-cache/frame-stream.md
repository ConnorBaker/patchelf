# Interpreting the retained sequence of ELF NOTE records

An ELF NOTE carrier represents an ordered sequence of framed records, followed by the bytes that its reader leaves unparsed. The resolution-cache observation selects descriptors from that sequence. Erasing a unique cache descriptor keeps the other records in order with their original spellings and padding. The named section reader enrolls only its first record. Decoder failure, a first-record stop and a cursor beyond EOF in final padding give different observations, even when the selected descriptors agree. [Maintained reader](../../editor/Editor/ResolutionView.lean#L14) · [Original eraser](OccurrenceErase.lean#L6) · [Sequence and its two interpretations](FrameStream.lean#L23)

The candidate's decoder separates the nominal width from the bytes present. Reading a descriptor needs the descriptor end in bounds. Subtracting a frame also needs its nominal end in bounds. Its eraser returns an absent marker for zero hits, refuses competing hits, a wrong requested descriptor or missing selected padding, and otherwise concatenates the foreign records and unread tail. A named first record can therefore be removed while the rest of the carrier survives byte for byte. [Decode](FrameStream.lean#L23) · [Erase](FrameStream.lean#L53)

## What follows from the original

For any ELF class and byte order, effective power-of-two alignment at least four, an ordinary runtime scan ending at exactly the original size with exactly the requested descriptor entails successful erasure. The returned bytes are the concatenation of the actual original foreign frames. Rereading them finds no cache and consumes exactly their size. The original cursor discharges the completeness of every visited frame. There is no independent partition to supply or output predicate to check. The proof uses Lean's byte-array slice and append equations, list membership under filtering, and the fact that decoding the concatenation of complete records returns the same sequence. These statements are about one carrier through the candidate reader. [Reparse](FrameStream.lean#L106) · [Original cursor theorem](FrameStream.lean#L177)

For every input, every alignment and either mode, concatenating all decoded raw frames followed by the exact unread suffix reconstructs the input. This includes a cursor beyond EOF. The full-cursor source theorem intentionally excludes a short final padding and the case where the retained tail is malformed. Some of those inputs still admit erasure. For example a valid cache followed by one extra byte can be erased, preserving that byte. [Reconstruction](FrameStream.lean#L215) · [Checked original boundary](RecordErasure.lean#L293)

## Legacy comparison and cost

The differential replay compares the maintained scanner's descriptor sequence **and** numeric cursor, plus all three outcomes and the full returned bytes of the original occurrence eraser. It tests every prefix of twelve streams, with leading, middle and trailing hits, duplicates, wrong type, wrong owner, oversized descriptor, nonzero padding and a literal trailing byte. It crosses four ELF formats, nine supplied alignments (0, 1, 3, 4, 5, 7, 8, 16, 32), both scan modes and three descriptor requests. All 49,256 scan pairs and 147,768 erasure pairs agreed. The erasure comparisons include repeated inputs. They supply evidence for equal returned bytes across those cases. [Differential enumeration](FrameStreamCheck.lean#L11) · [Original projection](NoteProjection.lean#L27) · [Whole-carrier product](OccurrenceErase.lean#L45)

The equality for the reader holds on **every** byte array, format, alignment and named-stop choice. Starting at zero, sum the nominal widths of the entire frame sequence. This recovers the aligned interval and the descriptor interval in carrier coordinates for each elected record. Projecting any function of those intervals and the descriptor bytes from the stream returns exactly the original ordered answers and cursor. The proof uses Lean's byte-array slice laws and its reduction of range iteration to list iteration. It compares the two readers' four-byte reads under both endiannesses. [Executable projection](FrameAgreement.lean#L19) · [General projection equality](FrameAgreement.lean#L108) · [Maintained reader equality](FrameAgreement.lean#L136)

The previous occurrence eraser accepts exactly the same single frame or reports exactly the same absence or refusal when it receives the stream projection. This covers duplicate hits, a wrong descriptor and a final aligned frame extending beyond the physical bytes. The file-level interpretation uses this election for the named bytes and separately for each declared or mapped carrier. It then subtracts the elected interval from that reader's original bytes. Lean proves equality of the entire returned value for every input. For a single hit, the bytes of every preceding foreign frame join into the original prefix, and the following untouched frames plus tail reconstruct the original suffix. The selected frame fits its raw bytes exactly when its aligned end fits the carrier. This accounts for both refusal and success at a truncated padding boundary. [Election equality](FrameAgreement.lean#L143) · [Subtraction and file interpretation](OccurrenceErase.lean#L53) · [Reconstruction around the hit](EraseAgreement.lean#L34) · [All-input equality of both erasers](EraseAgreement.lean#L85)

The split below measures physical source with newlines. Shared imports and the higher whole-file product are outside both slices.

| Carrier scope | Lines | Bytes |
| --- | ---: | ---: |
| Maintained scan including documentation, lines 14–30 | 17 | 816 |
| Legacy research projection and map law, lines 6–61 | 56 | 2,462 |
| Legacy research eraser, selected and subtraction laws, lines 6–43 | 38 | 2,031 |
| Legacy complete-source derivation through its theorem, lines 1–285 | 285 | 15,248 |
| **Legacy total for these slices** | **396** | **20,557** |
| Candidate data and executable scan/erase, lines 1–65 | 65 | 2,438 |
| Candidate source, reconstruction and erasure laws, remaining lines | 158 | 7,347 |
| **Standalone candidate** | **223** | **9,785** |
| Coordinate projection and compatibility proof against previous definitions | 154 | 8,445 |
| Compatibility proof for the complete result of erasure | 116 | 5,192 |
| **Candidate and both comparisons** | **493** | **23,422** |

The old module also contains 29 lines of in-file controls and has a separate 33-line linked-package probe. The new differential replay and benchmark add 58 lines and 2,682 bytes. Its tests invoke the old implementations as oracles. The 154-line comparison includes the 15 physical lines defining the located projection, plus imports, proofs, documentation and spacing. It imports the previous definitions as comparison targets. The candidate eliminates the separate source partition for its own eraser. Archiving both compatibility proofs costs another 270 lines. The combined total is 97 lines and 2,865 bytes above the 396-line legacy comparison. Both compatibility modules import those earlier implementations to state their equalities. This is a research comparison cost. The cost of a public eraser and its file-level guarantees depends on which implementation the file writer can retire. [Legacy source and controls](RecordErasure.lean#L261) · [Existing linked-package probe](RecordErasureCheck.lean) · [Candidate source](FrameStream.lean#L177)

In a single same-machine Lean 4.36.0-rc2 interpreted run, 25 scan-and-erase pairs on a unique leading hit followed by 64, 1,024 and 4,096 foreign frames took 40/365/1,412 ms with the legacy definitions and 44/400/1,565 ms with the candidate. Each input had a varying extra byte and all checksums agreed. The candidate materializes the raw bytes of every visited record and uses a right fold for concatenation. These timings cover this synthetic carrier only; neither native package latency nor peak memory was measured. This experiment supports deriving erasure from the shared frame sequence. It provides no basis to replace the maintained public editor at matched behavior and cost. [Timing loop](FrameStreamCheck.lean#L40)

From the repository root with the pinned SDK and built theory imports:

```sh
(
  set -eu
  cd theory
  notes=../research/production-resolution-cache
  work=$(mktemp -d)
  trap 'rm -rf -- "$work"' EXIT
  export LEAN_PATH="$work:$(lake env printenv LEAN_PATH)"
  for mod in FrameStream NoteProjection OccurrenceErase FrameAgreement EraseAgreement; do
    lean -DwarningAsError=true --root="$notes" -o "$work/$mod.olean" "$notes/$mod.lean"
  done
  leanchecker --fresh EraseAgreement
  lean --run "$notes/FrameStreamCheck.lean"
  for n in 64 1024 4096; do
    for variant in old new; do
      lean --run "$notes/FrameStreamCheck.lean" bench "$variant" "$n" 25
    done
  done
)
```

## Selecting the stream scanner in the complete command

On the AArch64 package command at `8e3300bd3`, replace the definition beginning with the “Framed cache identities” comment and ending before `structure Views` in `Editor.ResolutionView` with the text from `structure Shape` through the end of `def scan` in `FrameStream.lean` at `15bfae64c`. Placing the definitions inside the original namespace preserves the existing import graph and every caller's entry. The replacement text has SHA-256 `c2ee01b8429160a8fdda600c73070637575f5770035cf555ff3d898cebe96407`. The calculation was performed on a temporary export of the selected editor and theory. The experimental definitions and binary were removed after the replay. [Selected reader](../../editor/Editor/ResolutionView.lean) · [Candidate definitions](FrameStream.lean)

The old scanner appends a descriptor only when a frame qualifies. The new scanner builds a list of records with their raw bytes, filters that list, then projects descriptor bytes. That extra representation also supports deriving erasure. Substituting only this projection leaves the public editor's existing eraser and its proof obligations in place. The equality of the descriptor sequence and cursor holds for all inputs by `FrameAgreement.scan_eq`. Both the entire theory build (140 jobs) and the existing public proof audit (148 jobs, including the registered axiom and type checks) passed without altering a downstream proof or importing the scanner comparison. The audit checks the public contracts against the chosen definitions. The separate all-input equality compares the two definitions themselves. [Universal comparison](FrameAgreement.lean) · [Registered proof audit](../../editor/proofs/Audit.lean)

| Counted scope | Selected lines / bytes | Stream projection lines / bytes |
| --- | ---: | ---: |
| Replaced scanner source | 18 / 817 | 48 / 1,758 |
| Command graph, 42 source files including native adapter | 5,543 / 289,879 | 5,573 / 290,820 |
| Maintained theory and its imports, 48 files | 5,953 / 310,552 | 5,983 / 311,493 |
| Both local products and registered proof sources, 102 files | 11,846 / 658,001 | 11,876 / 658,942 |
| Native executable bytes | 8,150,000 | 8,150,648 |

The comparison adds 30 maintained lines and 941 source bytes at the same public guarantees. The universal comparison proof remains a separate research cost. At carrier scope Lean proves equal erasure results on all inputs. This native substitution changes the scanner alone, so it retains the original file-level erasure path. [Source-graph counter](../measure-theory.py) · [Carrier-level comparison](#legacy-comparison-and-cost)

Using the same freshly built fixtures and scratch path, each binary ran all six pinned upstream cache scripts. `no-pie` and `search-hint` passed on both; `edits`, `stale`, `symtab` and the base script reached the same failures. Exit status, stdout, stderr and all 29 resulting ELF files across the six scripts agreed byte for byte. Both ordinary preparation paths passed the combined SET, REPLACE and BUILD replay, including provider withdrawal (guest 46, 127, 46). The linked zlib contribution, cached replacement, descriptor-alias and BUILD warning/refusal controls passed. The compared native digests start with `3aff5d75a1a7` and `6fd36b610adf`, respectively. [Pinned cache scripts](https://github.com/NixOS/patchelf/tree/2b4b49d36b62690860414dd127f567be4f1f3208/tests) · [Compound command](public-phases.py) · [Running package](package-observation.py) · [Descriptor alias](../compact-editor/bounded-spelling-roots/mode/descriptor-alias.py) · [Warnings and refusals](../../theory/tests/cache_build.py)

The timing fixture uses the six-byte foreign descriptor from `mapped-note.py` with the original dependency `NopeX`. The two stress fixtures append 127 or 1,023 copies of a 20-byte little-endian foreign record (name size 4, data size 4, type 3, name `ABC\0`, payload `data`). Only the containing PT_NOTE and LOAD file and memory sizes are extended. Each ordinary `--replace-needed NopeX Nop --output …` invocation starts from the same linked input. Both binaries emitted byte-identical outputs at each width. Independent live calls changed from 65 to 87 and the mapped carrier remained byte-exact. Each tool took three separate invocations per batch, alternating the two tools' order for 19 paired batches and discarding the first two. Times are median milliseconds per invocation on this host. The paired ratios and their interquartile ranges show the observed variation. [Original fixture](../compact-editor/bounded-spelling-roots/mode/mapped-note.py) · [Versioned guest and live carrier](../compact-editor/bounded-spelling-roots/mode/descriptor-alias.py)

| Records / file bytes | Selected ms | Stream ms | Median paired ratio (Q1–Q3) |
| --- | ---: | ---: | ---: |
| 1 / 70,412 | 53.292 | 53.120 | 0.998 (0.949–1.054) |
| 128 / 72,952 | 52.260 | 53.365 | 1.034 (0.960–1.064) |
| 1,024 / 90,872 | 55.477 | 56.103 | 1.019 (0.983–1.073) |

All three paired interquartile ranges include 1. Whole-command latency on this package provides no clear performance reason to select the larger scanner. The independent design question is whether the shared record sequence can retire an actual public erasure path and its proof while preserving the full file and package contracts.
