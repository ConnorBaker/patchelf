# Interpreting the retained sequence of ELF NOTE records

An ELF NOTE carrier represents an ordered sequence of framed records, followed by the bytes that its reader leaves unparsed. The resolution-cache observation selects descriptors from that sequence. Erasing a unique cache descriptor keeps the other records in order with their original spellings and padding. The named section reader enrolls only its first record. Decoder failure, a first-record stop and a cursor beyond EOF in final padding give different observations, even when the selected descriptors agree. [Maintained reader](../../editor/Editor/ResolutionView.lean#L14) · [Original eraser](OccurrenceErase.lean#L6) · [Sequence and its two interpretations](FrameStream.lean#L23)

The candidate's decoder separates the nominal width from the bytes present. Reading a descriptor needs the descriptor end in bounds. Subtracting a frame also needs its nominal end in bounds. Its eraser returns an absent marker for zero hits, refuses competing hits, a wrong requested descriptor or missing selected padding, and otherwise concatenates the foreign records and unread tail. A named first record can therefore be removed while the rest of the carrier survives byte for byte. [Decode](FrameStream.lean#L23) · [Erase](FrameStream.lean#L53)

## What follows from the original

For any ELF class and byte order, effective power-of-two alignment at least four, an ordinary runtime scan ending at exactly the original size with exactly the requested descriptor entails successful erasure. The returned bytes are the concatenation of the actual original foreign frames. Rereading them finds no cache and consumes exactly their size. The original cursor discharges the completeness of every visited frame. There is no independent partition to supply or output predicate to check. The proof uses Lean's byte-array slice and append equations, list membership under filtering, and the fact that decoding the concatenation of complete records returns the same sequence. These statements are about one carrier through the candidate reader. [Reparse](FrameStream.lean#L106) · [Original cursor theorem](FrameStream.lean#L177)

For every input, every alignment and either mode, concatenating all decoded raw frames followed by the exact unread suffix reconstructs the input. This includes a cursor beyond EOF. The full-cursor source theorem intentionally excludes a short final padding and the case where the retained tail is malformed. Some of those inputs still admit erasure. For example a valid cache followed by one extra byte can be erased, preserving that byte. [Reconstruction](FrameStream.lean#L215) · [Checked original boundary](RecordErasure.lean#L293)

## Legacy comparison and cost

The differential replay compares the maintained scanner's descriptor sequence **and** numeric cursor, plus all three outcomes and the full returned bytes of the original occurrence eraser. It tests every prefix of twelve streams, with leading, middle and trailing hits, duplicates, wrong type, wrong owner, oversized descriptor, nonzero padding and a literal trailing byte. It crosses four ELF formats, nine supplied alignments (0, 1, 3, 4, 5, 7, 8, 16, 32), both scan modes and three descriptor requests. All 49,256 scan pairs and 147,768 erasure pairs agreed. The erasure comparisons include repeated inputs. They supply evidence for equal returned bytes across those cases. [Differential enumeration](FrameStreamCheck.lean#L11) · [Original projection](NoteProjection.lean#L27) · [Whole-carrier product](OccurrenceErase.lean#L45)

The equality for the reader holds on **every** byte array, format, alignment and named-stop choice. Starting at zero, sum the nominal widths of the entire frame sequence. This recovers the aligned interval and the descriptor interval in carrier coordinates for each elected record. Projecting any function of those intervals and the descriptor bytes from the stream returns exactly the original ordered answers and cursor. The proof uses Lean's byte-array slice laws and its reduction of range iteration to list iteration. It compares the two readers' four-byte reads under both endiannesses. [Executable projection](FrameAgreement.lean#L19) · [General projection equality](FrameAgreement.lean#L108) · [Maintained reader equality](FrameAgreement.lean#L136)

The previous occurrence eraser accepts exactly the same single frame or reports exactly the same absence or refusal when it receives the stream projection. This covers duplicate hits, a wrong descriptor and a final aligned frame extending beyond the physical bytes. The file-level interpretation uses this election for the named bytes and separately for each declared or mapped carrier. It then subtracts the elected interval from that reader's original bytes. Full equality of that subtraction with the candidate's concatenation of retained frames and its unread tail remains open. [Election equality](FrameAgreement.lean#L143) · [Subtraction and file interpretation](OccurrenceErase.lean#L53) · [Candidate concatenation](FrameStream.lean#L55)

The split below measures physical source with newlines. Shared imports and the higher whole-file product are outside both slices.

| Carrier scope | Lines | Bytes |
| --- | ---: | ---: |
| Maintained scan including documentation, lines 14–30 | 17 | 816 |
| Legacy research projection and map law, lines 6–61 | 56 | 2,462 |
| Legacy research eraser, selected and subtraction laws, lines 6–43 | 38 | 2,031 |
| Legacy complete-source derivation through its theorem, lines 1–285 | 285 | 15,248 |
| **Legacy total for these slices** | **396** | **20,557** |
| Candidate data and executable scan/erase, lines 1–65 | 65 | 2,438 |
| Candidate source, reconstruction and erasure laws, remaining lines | 158 | 7,363 |
| **Standalone candidate** | **223** | **9,801** |
| Coordinate projection and compatibility proof against previous definitions | 154 | 8,445 |
| **Candidate and comparison** | **377** | **18,246** |

The old module also contains 29 lines of in-file controls and has a separate 33-line linked-package probe. The new differential replay and benchmark add 58 lines and 2,682 bytes. Its tests invoke the old implementations as oracles. The 154-line comparison includes the 15 physical lines defining the located projection, plus imports, proofs, documentation and spacing. It imports the previous definitions as comparison targets. The candidate eliminates the separate source partition for its own eraser. The 19-line difference between the two measured slices includes the compatibility proof, and leaves the complete file-level realization and its cost open. [Legacy source and controls](RecordErasure.lean#L261) · [Existing linked-package probe](RecordErasureCheck.lean) · [Candidate source](FrameStream.lean#L177)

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
  for mod in FrameStream NoteProjection OccurrenceErase FrameAgreement; do
    lean -DwarningAsError=true --root="$notes" -o "$work/$mod.olean" "$notes/$mod.lean"
  done
  leanchecker --fresh FrameAgreement
  lean --run "$notes/FrameStreamCheck.lean"
  for n in 64 1024 4096; do
    for variant in old new; do
      lean --run "$notes/FrameStreamCheck.lean" bench "$variant" "$n" 25
    done
  done
)
```
