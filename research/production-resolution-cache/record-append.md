# When can the named and mapped NOTE readers share a cache record?

The original program note is a fully consumed, 24-byte GNU-owner record. On the same bytes it contributes no Nix cache descriptor under either alignment 4 or 8. The installation model has one needed name `foo`, search path `/p`, readable provider and no deferred search. Lean reduces the existing resolver to a 13-byte descriptor spelling `foo\0=/p/foo\0\0`. Its canonical note occupies 36 bytes. [Kernel-checked definitions and controls](RecordAppend.lean) · [Actual resolver](../../editor/Editor/ResolutionSearch.lean)

| Reader | Input | Observed cache descriptors | First unconsumed offset |
| --- | --- | --- | --- |
| Named, 4 | Canonical packet | Requested descriptor | 36 |
| Mapped, 4 | Original then canonical packet | Requested descriptor | 60 |
| Mapped, 8 | Same concatenated bytes | Empty | 24 |
| Mapped, 4 | Canonical packet, original, canonical packet | Two requested descriptors in order | 96 |

Lean checks these values in all four class and byte-order combinations. Inserting a trailing byte in the original leaves its 4-aligned cache observation empty but prevents the subsequent canonical record from being recognized. At alignment 8 the original was completely consumed and the appended record still fails. Its declared payload would end at byte 61 in a 60-byte stream. [Byte scanner](../../editor/Editor/ResolutionView.lean) · [Encoder](../../editor/Editor/ResolutionErase.lean) · [Source offer for the single original program note](TailBuild.lean)

For *any* descriptor and two overlapping payload windows at displacement `k ≤ size`, one byte string supplies both windows exactly when the suffix starting at `k` equals the prefix of length `size − k`. Appending the unmatched final `k` bytes to the descriptor constructs such a representation. The proof uses Lean’s existing `ByteArray.extract_append` and `ByteArray.extract_extract`. Here the named reader wants the payload at byte 20 of the header. The 8-aligned mapped reader wants it at 24. The proposed resolver output differs at indices 0 and 4. This rules out **every representation with both descriptors at those offsets of one header**. More generally, if the final pair of bytes occurs only at the end and the two windows overlap by at least two bytes, equality would force that pair to occur earlier. The named section and runtime carrier can occupy different records. [Constructive overlap law and impossibility witness](RecordAppend.lean)

The scanner treats all alignments up to 4 identically on every byte string. The bounded first-BUILD trial elects alignment 4 and checks the full prospective note state. A generic append law for every completely parsed original at that alignment remains open. The controls above establish the exact bytes for their inputs, the full domain of the two-window inverse, and the first named-record rule on arbitrary bytes. They do not establish which PT_NOTE a whole-file edit can move or the original conditions that suffice for the whole public command. [First-BUILD constructor](TailBuild.lean)

Regenerate the proofs from the repository root with `cd theory && lake env lean ../research/production-resolution-cache/RecordAppend.lean` using the repo's pinned SDK.
