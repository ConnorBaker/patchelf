# All five public readings succeed

The shipped `PackagingAppend.Result` already implies successful runtime geometry on the source, middle and removed files. Its retained name reading starts with the exact `RuntimeRoles.capture` used by geometry. A capture error would make that name reading fail. Successful eager-version reading independently implies the same fact. Describing geometry as possibly failing at this result boundary was too weak.

[CommonReadings.lean](CommonReadings.lean) proves this directly on the actual readers. `result_success` gives success of all five readers on each of the three files. `common_success` strengthens the existing old/new comparison: each of the five readers returns one shared successful value on both middle files, and one shared successful value on both removed files. The source also has all five successful readings. Path readings differ between insertion and removal as specified; retained geometry, name queries and versions keep their existing guarantees.

These are consequences of the published result fields. There is no new source predicate, target check, writer or runtime work. This closes the partial-geometry caveat at the public result boundary, without making the standalone geometry reader total on arbitrary ELF buffers. It does not add loader validity or broader observation adequacy.

Build the [published parent](../../README.md) and its existing comparison modules first, using their pinned coherent imports. Then run from any directory:

```sh
python3 verify.py --lake "$LAKE" --mathlib "$MATHLIB" --imports "$PARENT_IMPORTS" --output "$FRESH_OUTPUT"
```

The script checks every supplied parent artifact against the compressed fingerprint, compiles only the additive proof and its axiom audit, and preserves commands and logs. This is one fresh proof leaf on an established coherent parent, not a fresh full closure. The parent is the independent `62383e5` candidate review, with `PackagingAppend` source SHA-256 `3d72ae3b2bdd2805de4632fa68984f6fdcbda7d39d042023edfdcf15b3c6bf9b`. No existing implementation or imports are retired. [Generated source counts and verification](receipt.json).
