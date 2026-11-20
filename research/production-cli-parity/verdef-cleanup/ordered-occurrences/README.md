# Ordered GNU version-definition names in the path-cleanup caller

Use the executable ordered occurrence interpretation as the reference for this cleanup proof. A definition contributes its auxiliary names in wire order, including every inherited parent and each repeated occurrence. Cleanup must preserve the names resolved through the elected pool while replacing the requested search path and clearing its obsolete bytes on admitted sources. The experiment retains the production CLI at its baseline pending a decision on the extra production code, intermediate array and changed malformed-input diagnostic. The isolated product is based on f6bdbde. [Original proof and caller](../README.md) · [Production change](product.patch) · [Proof and source qualifier changes](proof.patch)

## What the executable computes

The existing runtime and section election now returns the selected definition index, count, definition span and string-table span. It checks the actual PT_DYNAMIC, active section/runtime entries, DT_VERDEF, DT_VERDEFNUM, DT_STRTAB, DT_STRSZ, LOAD backing and numeric section links. At that span the original two counted relative chains produce an ordered array of offsets. Each offset is then resolved by the actual string table lookup through its first NUL. Public `readVersionDefinitions` still returns the selected section index, raw definition rows and ordered offset/name pairs. This is a name-retention observation for path cleanup. It does not model arbitrary changes to version identities, hashes or inheritance relationships. [Product implementation](product.patch)

The compiled `definitionNames_iff` states that returning a particular array of pairs is equivalent to two conditions. The structural read returns the array of their first components, in order. Every pair’s offset resolves to its second component. The same equation constructs the denotation in a changed pool. The full production-call proof derives the destination election and the individual string lookups, including the terminating NUL, from the source and the writer’s byte support. The source qualifier no longer separately executes the raw name parser to check a fact already entailed by the successful public source read. Array/list traversal uses the pinned Lean 4.29.1 library theorem `Array.mapM_eq_mapM_toList`. The whole proof still includes the header, table, slot, alias and dispatch obligations of the original cleanup. [Equation, election transport and public caller](proof.patch) · [Compiled audit and actual cleanup execution](cleanup.json)

## Distinguishing cases

| Input | Actual reader and strict source qualifier | Actual CLI |
| --- | --- | --- |
| Ordinary versioned DSO | Ordered names resolve and source qualifies | Clears obsolete full path, versioned export returns 42 |
| Parent-bearing DSO | Returns `(94,base.so), (102,V1), (105,V2), (102,V1)` and qualifies | Both writers emit identical bytes |
| Only inherited-parent offset changed to the path suffix | Last pair becomes `(166,lib)` and cleanup qualification declines | Both CLI writers preserve the live name |
| Naturally shared `lib` suffix | Actual version name resolves into old path, cleanup qualification declines | Fallback retains old full path, new path works, versioned export returns 42 |
| Parent names nonzero empty string | Resolves empty text at the final NUL, cleanup qualification declines | Both CLI writers succeed |
| Removed final NUL, short auxiliary area, truncated file | Both readers refuse each source | CLI refuses the first and third, fallback succeeds on the short auxiliary area |
| Earlier invalid name plus later invalid relative link | Incumbent reports invalid Verdaux name. Candidate reports invalid VERDEF next link | Both choose fallback and emit identical bytes |

All nine classifications use source and target public readers independently, with actual class-path CLI invocations. Seven succeed and produce byte-identical outputs across writers. Two refuse. Only the two named loaded-export cases in the native receipt exercise `dlvsym`. These controls and the source-qualified theorem leave equivalence of all input diagnostics and unrestricted production parity open. [Paired control data](controls.json) · [Exact reader invocation](Observe.lean) · [Native runs](cleanup.json)

## Comparison with simultaneous NEEDED and VERNEED substitution

Both callers use the same partial `StringTable.lookup` on raw bytes. Suffix starts can denote live names. For VERDEF, each ordered occurrence resolves an offset in its runtime-corroborated linked pool. For substitution, `Site.names i` is the pair of lookups at one physical index in **two independently elected pools**. A stored realization exists exactly when the two requested names have a common representable index within both tables. The actual `Site.choose_iff` decides that bounded inverse image. On the split-pool fixture, old index 109 denotes `(libalpha.so, libzebra.so)`. Index 112 denotes the requested `(alpha.so, zebra.so)`; the provider executes. Assuming equal pools or checking a single lookup loses this admitted case or accepts an invalid code. [Actual sites, common-index law, public read and writer](../../after-runpath-frontier/needed-substitution/StoredNeeded.lean) · [Fixture and source-specific outcomes](../../after-runpath-frontier/needed-substitution/README.md)

The shared operation is resolving source-elected offsets with the existing CString reader and constraining the values observed at those offsets. The structural readers differ. VERDEF walks `vd_next` and every `vda_next`. The substitution reader pairs each DT_NEEDED value with its runtime/section owners and follows `vn_next` to collect each `vn_file`. Its name-edit action can request two different replacements at one physical word; the cleanup proof preserves every relevant name at its original offset. No common traverser or new generic resolver was added. A shared implementation would need to preserve these different owner and arity equations and reduce the combined caller cost. [VERDEF implementation](product.patch) · [Substitution caller](../../after-runpath-frontier/needed-substitution/StoredNeeded.lean)

## Measured source cost

| Charged source, physical lines | Original | Candidate | Change |
| --- | ---: | ---: | ---: |
| Product VersionDefinitions | 89 | 110 | +21 |
| Production Patchelf.Main, 72 project modules | 23,060 | 23,081 | +21 |
| VerdefNames and VerdefSelect proof files | 149 + 270 | 74 + 282 | −63 |
| Complete proof core and qualifier/witness source | 1,325 + 355 | 1,261 + 353 | −66 |
| Complete QualifyControls project imports, 43 modules | 9,376 | 9,331 | −45 |

The 43-module total includes the meta import of SchemaDSL from Schemas. The earlier 42-module inventory omitted its 1,218 physical lines from both sides. The whole caller saves 41 nonblank lines and the production executable source grows by 16 nonblank lines. The audit driver is unchanged at 12 physical lines. The candidate introduces an intermediate array of offsets; no runtime or memory improvement was measured. No production code was retired in the selected branch. [Measured source hashes and import counts](costs.json) · [Inventory code](measure.py) · [Pinned sources and build](build.json)

## Reproduction

Use separate f6bdbde product worktrees and Lean 4.29.1. Apply `patch -p1 < product.patch` from the candidate worktree root and build both products with `lake build` in their `lean` directories. Copy the [original proof directory](../README.md) from ecaf80d into two separate directories. Apply `patch -p1 < proof.patch` from the candidate proof directory. Run each directory’s `replay.py` with its own `--lean`, built `--project` Lean directory, matching CLI `--binary` and fresh `--result`. This compiles the research closure, runs its owned-declaration audit and makes the ordinary and natural DSOs. The original caller consumes source code and object files from the same product revision. [Build and patch fingerprints](build.json) · [Replayed evidence](cleanup.json)

The parent-bearing `base.so` comes from the existing version-owner fixture and version script, built with the compiler arguments in its replay. Pass these three DSO sources to `controls.py` along with the two project directories, proof result directories, CLIs, pinned Lean executable and a fresh output directory. Source hashes are checked across both invocations; targets are written separately. The inventory accepts the same original/candidate source directory pairs. [Version-owner fixture generator](../../after-runpath-frontier/version-owner-controls/replay.py) · [Paired script](controls.py) · [Measurement script](measure.py)

A [native allocation and time comparison](runtime/README.md) subsequently measured three additional small allocations totalling 72 bytes per complete read across all three tested chain sizes. It also checks the full edit against no-reader startup controls.

[All-input reader and fallback equivalence](adequacy/README.md) now proves the historical migration law. The isolated current-87ac76c compatibility trial includes the actual qualified GNU cleanup and literal production insertion proofs.

The [combined 5318 proof transport](joint-5318/README.md) rechecks the stronger byte-indexed insertion endpoint and GNU source-useful cleanup with the actual NEEDED and shared table-reader changes. It includes an actual foreign CLI diagnostic counterexample.
