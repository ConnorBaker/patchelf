# Rejected acquisition-sharing comparison on 2f7b2b94

The tested change passes the normal removal caller's already elected `PathNameSource` through `advanceLeadingPath`, `advanceWithAnchor` and `advanceFamily`. Each existing entry defaults to the original acquisition. The normal `chooseRemoval` supplies its source only to the final advance fallback. Placement, licensed cells, original-field demands, candidate order and final confirmation are unchanged.

**Do not select this as a concision improvement.** It adds six physical/six nonblank production lines, retires no module or import, and introduces supplied-context plumbing. It does remove one complete source acquisition on the advance fallback, but the finite interpreter timings do not establish a practical speed gain. This comparison is evidence of a rejected design, not an additional editor or completed source-useful proof.

## Source meaning and exact comparison

`OriginalAdvance.lean` mechanically copies the old `advanceFamily` body with only its declaration name changed. `original_default_exact` proves by `rfl` that the changed default is identical to that original body on every input. The original final search is also preserved.

`CachedAdvance.advanceFamily_cached` proves equality of the **entire** returned family when the supplied source is the result of actual `pathNameSource src`. This includes function fields, demands, retained reads and confirmation, rather than a selected fingerprint. `CallerExact.removal_acquired_exact` connects the actual normal acquisition to the actual `chooseRemoval`, preserving successful bytes and error strings on all inputs. `removal_observations_exact` applies the same actual parse, full view, indexed/traced table query, runtime stop reader and complete path-name reader to both results. No second decoder or finite observation surrogate is introduced.

These are pure operation equalities. They do not prove IO equivalence on arbitrary filesystems. The new supplied-source argument is not independently validated; no behavior-preservation claim is made for arbitrary invented `PathNameSource` values or arbitrary external calls to the old `chooseRemoval` with such a value. All old default advance entry points retain their original behavior. Actual normal callers obtain the value from the source reader.

Twelve focused cases execute the actual `Patchelf.CLI.runFlags` through the pinned 4.29.1 interpreter on both source cuts and compare with the immutable original native binary. Nine accept and three refuse, with exactly equal exit status, stdout, stderr and output bytes. Inputs are hashed before and after; none changes. Cases cover hidden/shortened symbols, independent row/flag conflicts, guarded GOT declarations, multiple original DYNAMIC views and ordinary apt. These are targeted controls, not a new whole suite. `normal-controls.json.gz` preserves complete results and individual timings; they are single noisy samples including elaboration and IO and support no speed claim.

## Cost and acquisition review

| Source scope | Original physical/nonblank | Candidate physical/nonblank |
| --- | ---: | ---: |
| PathDynamicAdvance | 163 / 154 | 169 / 160 |
| Flags | 781 / 741 | 781 / 741 |
| Actual Flags project import cone, 96 modules | 27358 / 24484 | 27364 / 24490 |
| Main project source cone, 97 modules | 27427 / 24546 | 27433 / 24552 |
| All tracked Lean files under lean/, 114 files | 33074 / 29755 | 33080 / 29761 |

These include erased proofs; they are not binary/runtime size. Main's source cone is measured, but its stale artifact was removed from the private overlay and not used or rebuilt. The actual interpreter entry imports freshly compiled Flags. Comparison sources and audit total 200 physical/186 nonblank; together with their shared Flags ancestors the checked comparison union is 101 modules, 27564 physical/24676 nonblank. The actual two-line interpreter entry has a 97-module 27366/24492 source cone. Support replay is 57 physical/nonblank lines. These are charged separately in `summary.json`; the 125-line original-body copy gets no production retirement credit. The exact compiler-derived project import/source inventory and per-file hashes are in `source-cost.json.gz`. SDK/Cli, version inclusion and reused FFI are separate inputs.

The remaining overlapping acquisition is not safely removable by substituting one record field: `MappedPathStop.prepare` calls `RuntimePathStop.read`, which additionally checks the AArch64 profile, unique runtime and linked DYNAMIC owners, their common file origin, valid linked pool and both sets of retained references through its traced reader. `pathNameSource` elects richer independent worlds but has a different domain. Sharing only their View would not prove identical errors or acceptance. Likewise, final advance confirmation and `checkRemoval` overlap, but deleting either requires an actual result/capture implication; none was assumed here.

The manually constructed survivor cells in `advanceFamily` also duplicate `RuntimePathStop.survivorCells`. A single shared row/edit operation is a smaller possible seam, but was not combined with this experiment and has no measured saving or acceptance result in this packet. The already separate `d128ff1b` dynamic-extent change is untouched.

## Reproduction and provenance

`candidate.patch` is the complete production delta; it is stored as a comparison and not applied in this commit. Sources and exact theorem/audit entry points are in `sources/`. Supply the established consistent compiled original `2f7b2b94` checkout, pinned Lean executable and a fresh output directory to `replay.py`. It copies only the necessary source files into an isolated overlay, verifies original project source hashes, removes changed and reverse Main artifacts, rebuilds the two changed modules and the comparison roots, and runs the real normal interpreter entry. It does not overwrite any parent facet, build a native executable, or rebuild the SDK.

To repeat finite IO controls, supply a JSON object mapping the twelve keys from `summary.json` to their immutable ELF inputs, plus the original native binary. Source digests must match the receipt. Fixture generators belong to the parent control packets; this packet does not pretend the private fixture origins in the raw receipt are portable inputs. The source equality replay needs no ELF fixtures.

The original parent binding authority is `/tmp/patchelf-actual-dynamic-got-v44nAxFt/bindings.json`, source `2f7b2b94`, native SHA `6c513a698ceea53d63872cee1f8a095fc6c0c5ad62fb58ceaa8f3b0b750f8606`. Fresh direct compilation bindings and the bounded source inventory accompany this comparison. They are not advertised as a new independent audit of every original parent transitive binding. Initial failed fixture-directory invocations and compiler tactic failures remain private failed evidence; their corrected successors are distinct.
