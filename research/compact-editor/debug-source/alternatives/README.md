# Does carrying the readback proof shorten DEBUG insertion?

The public operation first reads the ordered numeric records through the first DT_NULL. An existing active DT_DEBUG returns the original bytes immediately. On an absent tag, the producer obtains permission, writes the prefixed records, and reopens the resulting bytes. Lean's `MonadAttach` for `ExceptT String Id` lets this same computation retain the equalities for its original and final reads. On failure its ordinary error propagates. The successful result pairs the file with a proof that an original reading existed and its requested transformation is the fresh result. The ordinary command projects the bytes. [Typed producer and source-proof change](typed.patch)

A competing direct implementation keeps the original return type throughout and derives the same success theorem afterwards by simplifying the ordinary `Except` cases. Both variants prove the active-tag identity and independently reconstruct the same useful changed file from its original records, one spare slot, and the original byte permissions. Both run the same checks on the same inputs. The checking script imports the original public producer directly from Git, builds the typed candidate and proves equality of their entire `Except String ByteArray` results for **every** original file. This includes the exact error text, emitted bytes and presence fast path under the frozen resources. [Direct variant](direct.patch) · [Universal equality](same_debug.lean.inc) · [Replay](replay.py)

| Choice | Ordinary Main cone, physical Lean lines | Additional changed-file proof | Combined |
| --- | ---: | ---: | ---: |
| Original producer and original postcondition proof | 2,278 | 184 | 2,462 |
| Direct producer and stronger success theorem | 2,270 | 184 | 2,454 |
| Typed producer and stronger success theorem | 2,266 | 183 | 2,449 |

The original postcondition theorem took a successful original reading as a premise. Both strengthened theorems derive its existence from operation success. The typed calculation saves five lines over the direct alternative at matched strength, including the change to the independently qualified original-file theorem. Both inherit the same prefix reader and writer. Neither measurement attributes the cost of those shared functions to the proof mechanism. [Original source proof and cost basis](../README.md) · [Direct and typed source verifier](replay.py)

On the AArch64 4.29.1 SDK, the two full linked executables occupied 5,613,368 bytes for the direct variant (SHA-256 `3eddc39f6953466cb22da929a173eee879d7ea2fa9c6d9186b41246d001ab302`) and 5,613,312 bytes for the selected typed variant (`2cf5242488cdec49068878340271584ac1e5bd452e43bd6b6748a19e4f7a3a5c`). They emitted identical changed GNU DSO bytes and both preserved those bytes on a repeated insertion. The 93-line verifier, 19-line comparison theorem and two source patches are research evidence outside the implementation and proof cones. [Native and kernel replay](replay.py)

The control product is Git `da16ea5772f1754aa837557273ecbf7d6d8436c9`, native SHA-256 `7b86bd449b8ab403a00e2da1f4132962efa6a081322bc4cddf630d8a0bf95197`. The source proof is drawn from Git `9b1cbabe852d11c035b3475c9fe477c4569d8964`. The universal equality compares the two producer designs on those exact permissions. Subsequent changes to capacity diagnostics, protected live bytes and admission require their own tests.

Run the following from the research checkout with the pinned Lean 4.29.1 SDK, including `leanchecker`, on PATH. The native comparison also requires GCC and GNU ld.bfd on the target machine. The runner reconstructs all inputs in a temporary directory, kernel-checks both proofs and the equality, and removes generated files.

```sh
python3 research/compact-editor/debug-source/alternatives/replay.py --native
```
