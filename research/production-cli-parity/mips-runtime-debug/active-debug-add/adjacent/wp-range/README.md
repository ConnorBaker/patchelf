# WP comparison for two actual MIPS row loops

Keep the ordinary induction in the source-qualified DEBUG insertion. On Lean 4.29.1, replacing its two induction proofs with the SDK traversal rules increases the public Exit cone from 32,580 to 32,613 physical lines across the same 128 project modules. The full imported module set, including the SDK, agrees at Exit. The two added direct imports of Std.Do.Triple.SpecLemmas therefore cost no additional SDK module there. The program and acceptance conditions are identical. [Two proof substitutions](loops.patch)

| Changed module | Ordinary → WP lines | Ordinary → WP compiled bytes | Lowest passing private theorem heartbeat limit | Median module compile seconds |
|---|---:|---:|---:|---:|
| MipsRowScan | 49 → 73 | 221,112 → 274,872 | 528 → 1,374 | 1.155 → 1.208 |
| Schedule | 64 → 73 | 223,048 → 239,120 | 473 → 816 | 0.429 → 0.423 |

Six alternating local compilations per variant produced the wall times, with concurrent jobs on the host. Heartbeats are the smallest passing Lean option determined by binary search on the individual declaration using one worker. [Raw measurements](measurements.json)

**Reading the original table.** The SDK's Spec.forIn_range needs a cursor invariant for both early termination and the exhausted range. At a nonempty suffix, the state equals the decoded prefix and its length is at most the first zero-tag index. At the empty suffix, the state equals the demanded result. Rejecting every exception in this triple derives the same successful Except equation as scanUntil. The existing direct induction needs only the current range index, remaining count and upper bound. Both consume the same source field and terminator hypotheses via decode_rows.

**Recovering the writer’s observations.** Spec.forIn_list can also invert the actual successful row-placement loop. The invariant retains every entry in the initial accumulator and the byte assignment for each visited index. For this success inversion the exception condition may be True, since placeMembers already has an actual successful run. The actual outer theorem still handles checkSpare, each relative operand write, and the first-row stringWord in original order. The WP specialization uses Type for the private list-element parameter to match the exception shape's universe. Its public placeMembers statement is identical for the genuine Span × ByteArray accumulator. In either formulation, original-read and planned-write membership replace the prior redundant per-row guards at the upstream source-qualified caller. Switching to WP removes no additional guard.

**Diagnostic discriminator.** A table with eight bytes and a single nonzero tag yields “unterminated dynamic table”. Asking for a ninth byte yields “invalid dynamic extent”. Both observations satisfy the exception-insensitive postcondition. An exception condition naming the diagnostic distinguishes them. With the source file empty and one supplied row, placeRow fails first at the spare-row requirement for a 16-byte declared table. Increasing that declaration to 24 bytes permits the zero-default scalar checks. A MIPS relative tag then fails its .value write, while an ordinary tag reaches the final .tag write. These malformed internal placement inputs test error order. [Executable controls](Diagnostics.lean)

The baseline is 82e66c0a8, production 35d369e22. Both variants rebuilt every affected proof module through Exit and RunProof (13 modules each); both kernels passed. Five original-source runs agreed in diagnostics and full output bytes, including three successful inputs with 27 original rows each. No native build or later SDK was used. [Output observations](cases.log) · [Whole-file digests](hashes) · [Source and import bindings](reverse.json.gz)

Run with the already-replayed traversal proof parents, product library and five fixture files. The script validates the inputs before comparing the variants and removes its scratch directory.

```sh
python3 replay.py /path/to/repo /path/to/lean-4.29.1 /path/to/fixtures \
  /path/to/traversal/proof /path/to/adjacent/proof /path/to/product/lib
```
