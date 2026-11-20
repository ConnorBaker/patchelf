# Library reuse for two-pool C-string agreement

Keep the existing Lean SDK formulation. It already transfers a library slice law into the actual ELF caller. Adding Mathlib or replacing lookup with `takeWhile` has no demonstrated benefit here. The independently compiled alternative below rearranges the same proof for a three-line saving; it is comparison evidence, not a selected implementation.

The source caller is `3d4db3fd`, which bounds a common pool by the minimum of independently elected runtime and linked extents at the same physical origin. [CommonPool.lean](CommonPool.lean) is the unchanged actual comparison proof. Its `extend` theorem rewrites the larger actual `ByteArray.extract` with the SDK split law, then consumes the actual `StringTable.lookup` append law. `lookup_iff` establishes:

```
lookup(extract(source, pos, pos + min(a,b)), i) = some text
  ↔ lookup(extract(source, pos, pos + a), i) = some text
    ∧ lookup(extract(source, pos, pos + b), i) = some text
```

There is no future target premise. [CommonReaders.lean](CommonReaders.lean) is unchanged and consumes the same extension law for actual `StoredRunpath.names` and `refStrings`, including their real string-index selection. It was freshly recompiled against the alternative append proof, not a copied list model.

| Library fact | Exact scope and actual use |
| --- | --- |
| `ByteArray.extract_eq_extract_append_extract` | Splits at an intermediate bound given `i ≤ j ≤ k`. Used directly by the actual `extend` proof. |
| `ByteArray.extract_extract` | Nested extraction is `extract (i+k) (min (i+l) j)`. It preserves clamping; it does not assert that the requested extent is backed. |
| `ByteArray.size_extract` | Result size is `min end source.size - begin`, not the declared length unconditionally. |
| `ByteArray.extract_append`, `getElem_append_left`, `extract_eq_empty_iff` | Support the actual recursive first-NUL read across extension. Both original and alternative use them. |
| `Nat.min_le_left/right`, `Nat.min_eq_left/right`, `Nat.le_total` | Discharge the complete minimum-bound proof without a Mathlib import. |
| `List.takeWhile_append` | Already in the pinned SDK. It computes a prefix even when there is no terminator, so it is not by itself an Option-valued C-string lookup theorem. |

These names/signatures were checked by the compiler. SDK sources are [ByteArray/Lemmas.lean](https://github.com/leanprover/lean4/blob/f72c35b3f637c8c6571d353742168ab66cc22c00/src/Init/Data/ByteArray/Lemmas.lean#L167), [List/TakeDrop.lean](https://github.com/leanprover/lean4/blob/f72c35b3f637c8c6571d353742168ab66cc22c00/src/Init/Data/List/TakeDrop.lean#L382), and [Nat/MinMax.lean](https://github.com/leanprover/lean4/blob/f72c35b3f637c8c6571d353742168ab66cc22c00/src/Init/Data/Nat/MinMax.lean). Local source hashes are recorded. The inspected Mathlib `25af27fb` [List/TakeWhile.lean](https://github.com/leanprover-community/mathlib4/blob/25af27fb7047bced697eba2c9c7932584be12c21/Mathlib/Data/List/TakeWhile.lean) adds facts such as `takeWhile_eq_self_iff`, not a theorem about this ELF reader. That checkout targets Lean 4.36.0-rc2; this comparison compiles only against production SDK 4.29.1 and makes no cross-SDK Mathlib compilation claim.

The remaining bridge concerns the actual recursive `StringTable.findNullFrom`: a successful read has found a first NUL before the old end; extension preserves all consulted bytes and the returned slice. [RetainedPoolRead.lean](RetainedPoolRead.lean) independently proves the identical existing theorem type by its generated functional induction. It uses the same SDK facts and adds no abstraction. Compared with the preserved [original](original-retained-pool-read.txt), the append proof file changes from 35 physical / 34 nonblank to 32 / 32 excluding the new one-line axiom audit. The unchanged 35-line common-pool and 45-line reader adapters give 115 → 112 physical lines for those three files, excluding the new audit. This modest rearrangement does not eliminate the actual reader bridge or its dependencies. No product lines are retired.

[Controls.lean](Controls.lean) executes seven checks through the actual lookup. On bytes `97,98,0`, bound 2 fails and bound 3 returns `97,98`; the smaller bound must include the NUL, not merely all returned bytes. An oversized bound on `97,98` still fails because extraction clamps. A present NUL gives a successful empty name, while a zero-length pool fails. `takeWhile` returns `97,98` for both terminated and unterminated input, falsifying a proposed replacement that omits termination evidence. These are executable checks, distinct from the kernel-checked general theorems. All audited general theorems use only the standard three axioms.

Run the four additive proof/control leaves against the matching coherent compiled product, with no production or normal executable build:

```sh
python3 replay.py --sdk /path/to/lean-4.29.1 \
  --production /path/to/lean --imports /path/to/coherent/olean --out /fresh/output
```

The replay checks the actual Basic and StoredRunpathReader source pins and records fresh object hashes. Caller-provided lower artifacts must satisfy the project's established consistent-ancestry protocol; direct object hashes alone do not certify their whole ancestry. Initial local attempts exposed an omitted empty-extract rewrite and recursive `simp` looping; both failed and received no proof credit. Final strict compilation and the clean replay passed without warnings, `sorryAx`, new axioms, native-decision proofs or Mathlib imports.
