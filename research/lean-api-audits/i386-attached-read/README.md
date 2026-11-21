# Capturing successful source reads in the i386 insertion qualifier

On Lean 4.29.1 the useful API-preserving change is a single declaration in the research geometry reader:

```lean
deriving instance DecidableEq for Format, Span
```

It replaces both hand-written decision procedures. Bare instance lookup immediately after `import ProjectedView` fails for each type. Both structures derive BEq and Repr in ClassView. The new generated instances have public declaration names; the old instance declarations have private names. Both variants support downstream instance synthesis. The full `Source.prepare` cone goes from 4,976 to 4,975 physical lines across 33 project modules and 43 direct project imports. The checker for each variant recompiles both GeometrySource and Preparation from source, even where Preparation's resulting module hash is identical. SDK libraries are outside those source counts. [Parent source and artifact bindings](bindings.json.gz) · [Exact sizes and hashes](results.json)

| 4.29.1 geometry variant | Module lines / source bytes | Whole preparation cone lines | Qualification scope |
| --- | ---: | ---: | --- |
| Original | 67 / 4,223 | 4,976 | Public capture helper polymorphic in the result universe |
| Derived instances, original capture | 66 / 3,918 | 4,975 | Same helper type and caller results |
| Derived instances, existing ExceptT instance | 65 / 3,895 | 4,974 | Same reached callers; helper result type restricted to Type 0 |
| Private constructor injectivity instances, ExceptT | 66 / 4,078 | 4,975 | Same reached callers and private names; same universe restriction |

The old SDK can capture an `Except String α` with `MonadAttach.attach (m := ExceptT String Id) r` for `α : Type`. Its `CanReturn` reduces through Id to the required equality. Case analysis on the result proves agreement including the original error string, with zero axioms. The transformer identifies the error and result universes, so this substitution cannot retain the existing helper's unrestricted `α : Type u`. The original direct `MonadAttach (Except String)` synthesis fails on 4.29.1. [Historical transformer](https://github.com/leanprover/lean4/blob/v4.29.1/src/Init/Control/Except.lean#L333-L336) · [Identity witness](https://github.com/leanprover/lean4/blob/v4.29.1/src/Init/Control/Id.lean#L71-L77)

On 4.36.0-rc2 the concrete Except instance supports independent result universe `u`. The original helper body equals `MonadAttach.attach r` for every `r : Except String α`, including all errors. Both strict elaboration and the independent kernel replay passed with zero axioms. The relevant core instance entered in a46c2a6764, available from v4.35.0-rc1 and stable v4.35.0. It requires no WP reasoning or additional import. The newer SDK result concerns the reusable capture equation. The complete i386 caller was compiled only on its pinned SDK. [Compiled equation](Concrete.lean) · [Core change](https://github.com/leanprover/lean4/commit/a46c2a6764) · [4.35 release candidate source](https://github.com/leanprover/lean4/blob/v4.35.0-rc1/src/Init/Control/Except.lean)

The reached source roster has 16 uses of `getRead` in five modules: one image identification, seven original preparation reads, three mapped path reads, four object acquisition reads and one relocation view read. The wrapper shares one implementation; it does not remove any of these sixteen executable reads. We proved complete all-input result equality for the actual bodies of `Model.enroll`, `Model.geometry` and `Source.prepare`, instantiating the Type-0 transformer and generated deciders. The comparison reconstructs those three unchanged bodies directly from the pinned sources, renaming only methods and the chosen capture operation. Equalities compare the dependent successful values as well as error diagnostics. Standard project axioms remain in the caller proofs. A full cold SDK migration or runtime speedup was not measured. [Comparison proof](Equations.template)

Seven fixture calls per variant cover both path tags at 4 KiB, 8 KiB and 32 MiB, and empty input. Both 4 KiB requests return 32 assignments and the same 11,424 output bytes as the actual allocator. Larger pages keep the original rounded-LOAD refusal; empty input keeps its profile refusal. [Recorded controls](cases.log)

Replay takes the two SDK roots, a verified 4.29.1 research prefix with original GeometrySource/Preparation, its product prefix, and the original source fixture and StageCases. The script verifies every recorded source, module hash and direct compiler binding before rebuilding the two affected modules. The public source inputs are GeometrySource at 54454c784 and Preparation/StageCases at e9431b3b2. The fixture is `2b4b49d3:tests/no-rpath-prebuild/no-rpath-i386`. No product editor or native build is involved. [Replay script](replay.py)

```sh
python3 replay.py --old-sdk "$SDK429" --new-sdk "$SDK436" \
  --research "$RESEARCH" --product "$PRODUCT" --fixture "$FIXTURE" \
  --stage-cases "$STAGE_CASES"
```
