# Reuse the existing path-role observation

The shipped theorem `Patchelf.Elf.ClassView.observe_eq` computes the retained and path subsequences of the actual `observePathRole` with two filters. The earlier 41-line length module reproved a property of the underlying Array.partition loop. The new module obtains normalization length from the existing theorem and the length equality of Lean's `List.filter_append_perm`. A role with at least two path rows becomes strictly shorter when a single requested row replaces those paths. Both results have the original theorem statements. [Revised proof](Lengths.lean) · [Earlier proof](../Lengths.lean)

The distinction affects import cost. The production aggregator imports PathRoleRequest. Its 79 lines depend on ClassPlacement, which the normal executable already reaches. PathRoleRequest itself is absent from the 146-module native Main graph, the 91-module PathOccurrences graph, and the strongest 156-module FirstCandidate graph. The registered public comparison imports the library privately. Publicly re-exporting its simp lemma changed downstream simplification in Cardinal and broke the matched proof. The private import lets downstream consumers compile the same sources. [Exact source and cost inventory](verified.json)

| Scope in physical Lean lines | Earlier | Reuse |
| --- | ---: | ---: |
| Authored length module | 41 | 24 |
| Optional authored comparisons, including both generated callers and identity proof | 285 | 268 |
| Complete Public comparison imports on 78a | 34,550 in 152 modules | 34,612 in 153 modules |
| Physical normal Main imports | 34,379 | 34,379 |
| Physical maintained FirstCandidate imports on 599 | 34,836 | 34,836 |

Use the existing role theorem when maintaining this comparison. It keeps a single project specification of the relation between the two subsequences and the actual partition. The complete optional comparison pays 62 lines for this choice on the pinned source tree. Existing aggregate consumers already pay the module's import cost. The product selection, acceptance and emitted bytes are unaffected. The optional migration includes 268 authored lines after this correction. Extracting smaller library modules or moving declarations would need a fresh matched comparison. [Original comparisons and caller boundaries](../README.md) · [Native upper-client bindings](../native-clients.json.gz)

Run the parent's replay with `--reuse-role-law`. It builds the omitted module from the pinned Git blob, re-elaborates all eight comparison modules against authenticated original 78a Flags and checks three kernel roots at 200,000 heartbeats with warnings treated as errors. [Replay](../replay.py) · [Kernel result](verified.json)
