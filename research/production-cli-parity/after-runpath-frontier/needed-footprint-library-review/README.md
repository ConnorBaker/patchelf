# Weakest preconditions at the public VERNEED replacement caller

Keep the direct relational footprint proof for this caller. A checked alternative uses the standard Except weakest-precondition instance, registers a specification for observing successful and failed Except results, and applies the standard bind rule. It proves the same useful-source theorem and runs the same public command, but adds eleven project source lines. Factoring only the direct successful-bind inversion saves three project lines with the same compiler imports. Neither result changes the supported inputs or addresses the dominant source cost. [WP alternative](wp.patch) · [Direct inversion](direct.patch) · [Measurements](receipt.json)

The existing denotation already has writer-like behavior. Running a query on a file returns an error, or a value and its ordered list of observed spans. Its extra law quantifies over a **second file**: if every recorded slice agrees, that same query succeeds with the same value and trace on the second file. To compose this law, the proof splits a successful source bind, applies the first query's replay to the prefix of the trace, uses its common value to select the continuation, then applies continuation replay to the suffix. The source applicability condition for an edit still proves byte agreement on the protected spans. The primitive `fetch` supplies its own two-file law. [Existing interpreter](../useful-stored-needed/NeededFootprint.lean) · [Actual useful condition, constructor and retained effect](../version-needed-aux/NeededUseful.lean)

### Matched 4.29.1 trial

Both variants kept the eleven project modules, real CLI, ordered GNU auxiliary groups, sparse emitter, error propagation and public theorem statements. The first error short-circuits the query; successful continuations append their spans after the first query's spans. The changes to bind concern erased proofs. The WP variant also replaces a manual dependent match with `MonadAttach.attach (m := ExceptT String Id)`, giving the same evidence on success and the same error on failure. The caller still needs its equation for successful attachment. Direct `MonadAttach (Except String)` fails instance synthesis in 4.29.1 and succeeds in 4.36.0-rc2; the transformer specialization compiles in 4.29.1. The suggested `Except.bind_eq_ok` was unavailable under `import Std` on both tested SDKs. [4.29.1 ExceptT instance](https://github.com/leanprover/lean4/blob/v4.29.1/src/Init/Control/Except.lean#L333-L336) · [4.36 RC2 Except instance](https://github.com/leanprover/lean4/blob/v4.36.0-rc2/src/Init/Control/Except.lean#L333-L337)

| Design | Project physical / nonblank lines | Compiler environment modules |
| --- | --- | ---: |
| Original | 2,484 / 2,198 | 825 |
| Direct success inversion | 2,481 / 2,194 | 825 |
| Matched `Std.Do.Triple.Basic` proof | 2,495 / 2,206 | 839 |

I counted the compiler's transitive import environment at `NeededUsefulMain`. The 14 added SDK modules contain 2,696 physical SDK source lines; these are separate from project-source costs. Importing the broader tactic module raised this to 20 modules and 5,300 SDK lines. The minimal strict WP variant passed the all-owned audit (1,972 declarations) and all sixteen baseline records, including exact positive buffer hashes, ordered readbacks, diagnostics and native controls. The untouched production baseline had 1,971 owned declarations. [Receipt](receipt.json) · [Baseline controls](../version-needed-aux/replay.py)

With specifications scoped to the first computation and its continuation, `mvcgen` plus `grind` proves success inversion under the ordinary 4.29.1 warning setting. The tactic emits its experimental warning with default options, which fails this project's warning-as-error build. A catch-all registered return specification initially matched the entire bind and left its inversion unproved. The strict matched alternative uses the public adequacy and triple rules directly. The two-file step and source clearance are still needed with either proof. [Scoped tactic probe](WPScoped.lean) · [4.29.1 adequacy and triple API](https://github.com/leanprover/lean4/blob/v4.29.1/src/Std/Do/WP/Basic.lean#L145-L157) · [Bind rule](https://github.com/leanprover/lean4/blob/v4.29.1/src/Std/Do/Triple/Basic.lean#L81-L99)

### RC and Mathlib checks

In 4.36.0-rc2, the newer `Std.WP` adequacy and `vcgen` discharged the same bind-inversion statement under strict defaults with the experimental tactic explicitly enabled. This is a standalone proof. Attempting to compile the whole pinned 4.29 caller under RC2 first encountered pre-existing `dif_pos` and `dif_neg` deprecations in production `Patchelf.Elf.Basic`. The evidence supplies no whole-caller RC migration. [RC probe](WPRC.lean)

On RC2 with Mathlib `25af27f`, I proved that `WriterT (List Slice) (ReaderT File (Except String))` implements exactly the original bind equation for arbitrary computations, including both failure positions and ordered append on success. Its module loaded 1,502 transitive modules, 101 under Mathlib. That is the standalone Writer import count; it cannot be added to the baseline count without accounting for shared imports. The standard ReaderT/Except weakest-precondition instance was found. No corresponding WriterT instance was inferred for the probed Reader/Except postcondition shape. A different relationally indexed specification could be defined, but would still have to account for the reported slices and the second file. No full Mathlib replacement or 4.29 Mathlib cold build was performed. [General executable equality](WriterRC.lean) · [Instance probe](WriterSpecProbe.lean) · [Mathlib implementation](https://github.com/leanprover-community/mathlib4/blob/25af27fb7047bced697eba2c9c7932584be12c21/Mathlib/Control/Monad/Writer.lean#L81-L112)

After building the unchanged eleven-module parent, reproduce either 4.29.1 variant using a fresh destination. The runner checks all parent source and artifact hashes, applies the patch, rebuilds all six affected modules and compares the public outputs with the frozen records. [Runner](replay.py) · [Parent build instructions](../version-needed-aux/README.md)

```sh
python3 replay.py --variant wp --lean "$sdk/bin/lean" --baseline "$build" \
  --fixture "$two_provider_fixture" --installed /usr/bin/apt /usr/bin/python3.12 --out "$fresh"
```
