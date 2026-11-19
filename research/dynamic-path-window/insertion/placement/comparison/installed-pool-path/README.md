# Activating an existing search-path string on an installed ELF

On pristine AArch64 `/usr/bin/bluetooth-sendto`, the path entries are absent and the first DT_NULL has value zero. The selected 2,661-byte dynamic string pool already contains `$ORIGIN/../lib` at byte index 2646. The certified CLI sets RUNPATH to that text without writing to the pool. The same source supports RPATH `/lib` at 2656, inside the longer string. Each output is 67,752 bytes and differs from its source at file offsets 64392, 64400 and 64401. The previous tag-only operation interprets its original residual as the string index, which is zero on this input. [Literal inputs, requests, output hashes and byte differences](evidence/controls.json) · [Root's independent runs](evidence/root-controls.json) · [Root receipt pins](evidence/root-controls-provenance.json)

| Request on pristine bluetooth-sendto | Selected index | SHA-256 of emitted file |
| --- | ---: | --- |
| RUNPATH `$ORIGIN/../lib` | 2646 | `c37bcbb81efaa4d294218c6e4ab9db6ccf99909f14ee964f60e47e09c97db382` |
| RPATH `/lib` | 2656 | `da9810234cd4053b8f2787e39effcbf5169be83cc6b78a58da9981016d60f85b` |

## What the theorem guarantees

The public request supplies **mode and text**. The source-side existence claim is that the actual runtime string reader decodes the requested text at some representable index of the selected pool. No caller-supplied index enters the CLI. `PoolSlot.locate` considers every byte position in file order, filters cheaply on the first byte, then uses the actual text reader. The existing `readText_suffix` theorem implies the filter retains every real match, including a suffix within another string. Selecting the first match is a realization policy. Its meaning is the decoded text. The original packaging history or liveness of the existing bytes is immaterial to this read-only pool operation. [Search and source resources](sources/PoolSlot.lean) · [Completeness from an actual source string read](sources/PoolSlotDomain.lean)

The remaining source conditions describe a supported placement family. The source Boundary selects the AArch64 ELF64 program, section and dynamic pool. The active table contains no paths. Both selected DYNAMIC views have room for the path and a following terminator, that following source row has a zero tag, and the entire chosen 16-byte row is clear of the elected source ranges. The source GOT observation supplies its optional retained word. The original first-null residual may have any value. Its old meaning is unnecessary because the new tag and index are derived together. Empty strings are distinct present requests in this research API. The separate command-level absent-empty behavior is outside this comparison. [Evidence-carrying selection and construction](sources/PoolSlot.lean)

Given these conditions, `PoolSlot.certified_useful` proves that the actual certified public computation succeeds. Its dependent result identifies the bytes of `PoolSlot.run` and carries the following interpretation.

- The target's runtime reader starts at its own ELF header, selects its program table, reads DYNAMIC and its runtime string pool, and yields the old ordered meanings followed by the requested path.
- The target's own section reader selects SHT_DYNAMIC by kind, follows its numeric link and walks the table to a terminator within the section's declared capacity. Its raw row list ends in the chosen tag and discovered index.
- Projecting this target interpretation to the ordered path and nonpath subsequences gives the same result as the existing Some request on the pathless input. The original prepend policy and the new trailing placement remain distinguishable by full interleaving.
- Every byte in the elected source protection ranges, including the linked pool and any selected GOT word, remains unchanged.

[Public effects, certified result and useful-source theorem](sources/PoolSlotEffect.lean) · [Library-backed reader transport and compatibility wrapper](sources/DirectSlotEffect.lean) · [Target section reselection](sources/DirectSlotSection.lean) · [Executable](sources/PoolSlotMain.lean)

## Where the source profile fails

- The genuinely new text `$ORIGIN/lib` is absent from the selected pool of pristine bluetooth-sendto, true and ls. The certified command refuses all three, with no output file. Creating new string storage requires a different resource and proof.
- Replacing the old residual with `2^64−1` leaves the positive result byte-identical. The complete-string request resets that value to 2646. On a synthetic pool with two copies of `/lib` the search chooses the first. The older source-history inverse has a stronger contract on its own domain, including the numerical origin. It continues to serve that caller.
- Making just the candidate value word the selected GOT referent forces the new operation to refuse. The old tag-only frame covers eight bytes. This writer can change all sixteen bytes in the row, so its clearance is stronger.
- With a source SHT_DYNAMIC ending immediately after the first terminator, the linking view cannot see the next terminator. The command refuses before emitting anything.

[All nine certified controls](evidence/controls.json) · [Portable fixture generation and replay](replay.py) · [Earlier exact-byte inverse](../trailing-reactivation/README.md)

The proof is scoped to the selected runtime and section observations. It does not certify all target Boundary/hash/version behavior, arbitrary loader histories, Solaris inter-entry adjacency, native behavior for every admitted file or production parity. The host AArch64 interpreter’s dependency listing selected the system libgnome-bluetooth for the input and the private package copy for the certified output. Its evidence records the file identities and equal library hashes. The ordinary GUI launch could not open a display. [Native selections and environment](../real-nonempty-path/README.md)

## What changed and what it costs

Three existing research modules gain consumer equations parameterized by an interpreted index and protected byte ranges. The tag-only caller still invokes these equations through its former API. This adjacent source variant keeps prior packages and frozen evidence immutable. Its parent files are from commit `0a0c0a015ba5d1cdfd797ebbbd409b9116f1c768`. [Shared typed-row readback](sources/DirectSlotPrefix.lean) · [Selected source and artifact ledger](evidence/source-cost-build.json)

| Whole Lean source measure | Modules | Physical lines | Nonblank |
| --- | ---: | ---: | ---: |
| Three replaced research files in the parent | 3 | 171 | 165 |
| Same three files with generalized reader laws | 3 | 219 | 209 |
| New source checker, completeness proof, certified effect and CLI | 4 | 203 | 181 |
| Prior residual proof-producing witness and old CLI, union | 152 | 17,418 | 15,788 |
| Those retained callers plus the new certified CLI, union | 156 | 17,669 | 16,013 |
| New certified CLI alone | 153 | 17,588 | 15,936 |

The matched retained-plus-new source union grows by 251 physical lines and 225 nonblank lines, in exchange for the independent source-text choice. These counts include erased proofs. They establish no production retirement or executable-size gain. The ten fresh files include all six old selected source-reverse dependents of the shared changes and the four new modules. All passed the pinned SDK's default recursion, 200,000 heartbeats and warning-free standard-axiom audit. The owner checked 1,242 transitive project artifact bindings from those ten original build records. The portable replay builds them again before exercising the nine source cases. [Build pins, DAG and complete source costs](evidence/source-cost-build.json)

For replay, use Lean 4.36.0-rc2, mathlib 25af27fb, and the established coherent research parent imports, including the verified runtime-removal and guarded-slot ancestors. Pass the comparison-package directory as `--scope`, the parent olean directory as `--parent`, and the matching untouched bluetooth-sendto, true and ls inputs. The replay builds in a fresh directory and verifies both the source and whole emitted byte arrays. See `python3 replay.py --help`. [Replay](replay.py)
