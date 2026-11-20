# Mathlib piecewise agreement on the actual scalar assignment caller

Keep the existing Std proof. Mathlib's `Set.eqOn_piecewise` applies to the real emitter, including compatible partial overlaps, but the complete replacement grows by 29 physical lines including its import. No production dependency or implementation change is selected.

The trial replaces **actual `StoredNeeded.emit_read`**, then recompiles the unchanged production `PathIndexAssignments` and its actual protected-frame consumer. It does not create another writer. The source is `fab139c675ce7f8ca5c050f0db138fa64b94a077`, with the same `fcbb0865` assignment helper used by the mode/frame caller. See the [source-useful scalar law](../dual-index-source-law/README.md) for the wider source-to-assignment result. This trial changes only the proof of retained source reads.

## Exact library formulation and measurement

The pinned API is [`Set.eqOn_piecewise`](https://github.com/leanprover-community/mathlib4/blob/25af27fb7047bced697eba2c9c7932584be12c21/Mathlib/Data/Set/Piecewise.lean#L115), lines 115–118, in Mathlib commit `25af27fb7047bced697eba2c9c7932584be12c21`:

```lean
EqOn (s.piecewise f f') g t ↔
  EqOn f g (t ∩ s) ∧ EqOn f' g (t ∩ sᶜ)
```

Here `s` is the set of actually assigned byte indices, `f` is the first applicable assigned byte, `f'` is original memory, and `t` is the protected source span. The new proof derives this function model from the actual `StoredNeeded.emit`; it derives agreement on assigned bytes from the existing finite `Licensed` equations. Outside the assigned set, the emitter retains the source byte. The conclusion is the same actual extracted `ByteArray` equality consumed by `assignPathIndices_frame`.

| Same public obligation | Physical lines | Nonblank lines |
| --- | ---: | ---: |
| Existing Std `emit_read` proof | 18 | 18 |
| Mathlib final `emit_read` proof alone | 9 | 9 |
| Required byte/set/license adapters | 37 | 35 |
| Complete Mathlib replacement block | 46 | 44 |
| Whole source delta, including one import | +29 | +27 |

The abstraction shortens the last step, while the finite-byte-to-function bridge retains the substantial license reasoning. The existing proof already uses Std's `List.exists_of_findSome?_eq_some` and `ByteArray.extract_eq_extract_iff_getElem`; replacing them is not needed to express this caller.

The identical imported-module audit records **433 additional loaded modules**, including elaboration dependencies: 186 Mathlib, 132 Aesop, 58 Batteries, 38 ImportGraph, 14 Qq and five Lake modules. Their source inventory is 91,017 physical / 74,090 nonblank lines. This is a marginal loaded-source inventory under an identical `Lean` audit import, not executable size, new authorship or a minimal runtime dependency claim. [Exact module/source hashes and counts](import-cost.json) retain the scope. Existing Mathlib artifacts are reused; this experiment does not claim a fresh Mathlib closure or a compiler upgrade decision.

## Actual partial-overlap discrimination

[Overlap.lean](Overlap.lean) uses the same actual emitter and license on two four-byte words at offsets 16 and 18. Equal zero assignments overlap and satisfy the license, including the protected source byte at 18. Requiring disjoint spans would reject that admitted case.

With proposed bytes `[1,2,3,4]` and `[9,8,7,6]`, the start offsets are still different, but the emitted byte at 18 is 3 in one order and 9 in the other. The license rejects their conflict. Without the license, the protected zero source byte changes. Thus neither distinct starts nor a finite-map commutation law for distinct scalar keys establishes this multi-byte caller's frame. A disjoint-union formulation would also discard the equal-overlap case. No necessity or completeness claim for the supported license follows.

These byte-array controls exercise the real assignment subfunction, not whole-ELF admission or native loading. Both branches pass the identical 22 ELF32 assignment controls, including coincident cells, partial overlaps, fixed tags 15/29, zero indices and source read frames, plus these nine overlap controls. Both actual caller audits report only `propext`, `Classical.choice` and `Quot.sound`. [Receipt](receipt.json), [Std audit](std-caller.log), [Mathlib audit](mathlib-caller.log).

## Reproduction and scope

The product uses Lean 4.29.1. The pinned Mathlib uses 4.36.0-rc2. This isolated experiment freshly compiles the actual nine-source production slice on 4.36, then two reverse dependents for the Mathlib variant. The common baseline needs one proof-only SDK adaptation: explicitly adding `Option.getD_some` to an existing `simp only` list. It changes no physical line or runtime definition and is applied to both branches. The seven unchanged dependency sources retain SDK deprecation warnings; the two proof leaves and actual caller pass warnings-as-errors. A first portable attempt incorrectly made those older dependency warnings fatal; its failed run is preserved separately. The unchanged helper and both executable control sets are compiled against each respective `StoredNeeded` artifact.

```sh
python3 reproduce.py \
  --mathlib /path/to/pinned-mathlib4 \
  --lake /path/to/lean-4.36.0-rc2/bin/lake \
  --out /path/to/new-empty-result-directory
```

The script reconstructs and hashes actual production sources from the included nine-source archive (optionally cross-checking Git with `--production-repo`), installs the exact candidate proof block, freshly compiles the slice with the default 200,000 heartbeat bound, compiles both proof leaves and real callers with warnings as errors, audits both real callers, and compares all 31 control outcomes per branch. Supply the already built pinned Mathlib dependencies. Original failed proof and harness attempts are summarized in the receipt; no result is inferred from them.

No selector, source applicability, emitted byte, format width, tag policy, upper reader or public command is changed. No production code or import is retired. This comparison settles reuse for this retained-byte proof; it does not establish whole ELF/loader safety, whole-caller performance or global concision.

The self-contained existing-source snapshot transfers 3,038 physical / 2,698 nonblank lines (135,440 bytes, 36,252-byte compressed archive), all existing production dependencies rather than new proof authorship. These transferred files are charged separately from the +29-line candidate delta.

## The assignment lists are a library relation

Production StoredNeeded.Aligned has exactly the two constructors of List.Forall₂. The defining library is Batteries.Data.List.Basic; Mathlib.Data.List.Forall2 supplies the downstream lemmas. Replacing the local inductive with a one-line abbreviation and importing Batteries compiles the actual assignment producer and its protected-frame caller. The helper changes from 513 to 512 physical lines including the import. Both proofs use the same three standard axioms and all 22 ELF32 results match. The trial used nine actual production modules at b83 under the Mathlib-compatible SDK, with the same one-line Option.getD_some proof repair in both versions. [Source replay](forall2.py) · [Pins and measurement](forall2-result.json) · [Batteries definition](https://github.com/leanprover-community/batteries/blob/4af7237d146261353907b06a01b6f3fc06cfa067/Batteries/Data/List/Basic.lean#L377)

Mathlib's forall₂_iff_zip then gives the exact resource condition for the actual Claimed predicate: equal cardinality and the claimed encoding at every paired position. An empty site list with one extra assignment has an empty zip and fails this condition. The production port currently depends only on Lean and Cli. This is a verified reuse candidate if Batteries is already a dependency, with one line saved here. Explicit clients using the old inductive's fully qualified constructor or recursor names would need their own compatibility review. [Compiled specialization and counterexample](AssignmentRelation.lean) · [Mathlib theorem](https://github.com/leanprover-community/mathlib4/blob/25af27fb7047bced697eba2c9c7932584be12c21/Mathlib/Data/List/Forall2.lean#L169)
