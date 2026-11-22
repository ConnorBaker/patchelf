# Which result the bare RUNPATH command publishes

On selected runtime `92d3438f4` (tests `7a53c7472`, documentation `03b09da90`), a successful separately placed string pool can lose to the preferred writer. A failed separate placement can also return a different diagnostic from the public command. The public interpretation therefore needs the ordered choice, the exact bytes prepared for writing, and the effects of publication. All executable source and the normal build come from the [selected native ledger](../normal-native-92d3438f4/). The proofs here change zero runtime lines.

## Public equation and its domain

* `mainSelects` and `command` connect the actual executable to `runFlags`, its parser, operand resolution, options and file loop for `--set-rpath WORD --output DEST input.elf`. A successful `resolvePathValue WORD 2 true` may advance the state or supply counted bytes. The output filename must be nonempty and literal. The runner reads `PATCHELF_DEBUG`, sets logging, logs the filename and invokes `flagFile` with the decoded operand, destination, default page size and force disabled. The catch prints the error and returns status 1; printing can itself fail. Any specialization to options with `debug=false` must account for the real environment read returning `none`. A present empty variable sets debug to true. The prior `literal_dash` theorem uses the SDK's forward pattern semantics. The previous `run_parsed_at` proof needs only `Patchelf.CLI.Flags` here. [Executable dispatch](MainEntry.lean) · [Parser and options](Argv.lean) · [Reused runner equation](ParsedAt.lean)
* `originalRoute` applies to bare unforced ELF64 little-endian ET_DYN at an arbitrary named file, with successful original typed parse, named-section checks and movable request. It requires registered original role acquisition, a changed singleton plain request, a true trailer, and resource-specific rejection of identity, stored reuse, shortening and numeric class writing. Whole-input preferred ordinary construction can succeed before claimed preservation fails. Its returned bytes must fail both the actual occurrence check and version repair. Under those conditions and the later split-body failure, the actual `flagFile` continuation is `recover`, at the real world state reached after the ordinary failure. [Composed public law](Boundary.lean) · [Preferred and class computations](Earlier.lean)
* `unforced` identifies the actual third candidate on every unforced input, independent of its success. Separate failure is discarded with `.toOption` and restores the ordinary diagnostic. If placement succeeds, preparation can fail with its own error. It checks the actual output bytes, program payloads and independently acquired mapped notes. Successful preparation calls the production `commitPrepared`. The supplied `--output` requests a write even if bytes equal the source. The command checks whether the named destination exists, writes, sets the executable bit on a newly created Unix file, then evaluates any requested unnamed-symbol warning. A warning or chmod failure after the write is observable. [All three outcomes](Recovery.lean) · [Runtime functions in the bound source](../normal-native-92d3438f4/main.json.gz)
* `splitError` discharges the later ordinary-body premise from the actual split bytes, their original typed string queries, changed requested meaning, absent cache owner and failed original storage alternatives. It needs the first concrete ordinary writer result, its rejected occurrence/repair finish, and a newly acquired target with the same page sizes. These facts explain exactly why the fallback skips every page retry. `cacheIdle` derives the no-op directly from original cache ownership. `rejectedAction` reduces the real StateT action even when cache invalidation is taken. Applying `ordinaryError` transports that rejection through restoration at the reached state. [Split-body reduction](SplitChoice.lean) · [Cache action](Cache.lean) · [State action](SplitBody.lean) · [Outer ordinary writer](Ordinary.lean)

The remaining sufficiency obligation includes the preferred whole-image writer result and the ordinary split writer result with its checked observations, from original semantic resources. A result-level chooser projection and the measured executions do not discharge those obligations universally. Preparing the winning separate image on useful original resources belongs to the [source-driven constructor](../from-original/). Equality of its bytes with an output is insufficient evidence that earlier candidates lost.

`enabledFile` accounts for the outside setup when consuming a reached file theorem. It takes the actual absent variable read, successful logging setup and processing log, and a file-action equality relating the state before the source read to the later state at which publication begins. It transports the caught action at that later state through the actual main. Early setup errors remain visible in the more general `command` equation. Its hypotheses do not imply that the necessary input read, earlier candidate failures or final write happen successfully. [Environment and reached-state equation](OneFile.lean)

## Discriminating controls

All probes use independently reconstructed original bytes, keep source and output paths distinct and check the source hash again after execution. Width is the exported object's ELF64 `st_size`. Destination hashes, every observation and the complete output/error trace are in the [ten-case matrix](controls.json). [Construction from the case-77 fixture](replay.py) · [Production calls exercised](Routes.lean) · [Original and reacquired resource checks](Facts.lean)

| Width | Operand | Preferred, class and ordinary results | Separate result | Public result |
|---|---|---|---|---|
| 1, 8 | `x` | All three can prepare 2,049 bytes. Preferred wins. | Prepares a distinct 67,081-byte file | The 2,049-byte preferred result |
| 1, 8 | 34-byte `$ORIGIN/../lib/long-directory-name` | Preferred rejects changed initial object; class and ordinary reject absent reusable spelling | 67,113 bytes | Exactly the separate result |
| 1, 8 | 255 copies of `x` | Same three earlier refusals, checked independently | 67,337 bytes | Exactly the separate result |
| 9, 32 | 34-byte request | The same three earlier refusals | 67,113 bytes | Exactly the separate result |
| 96 | 34-byte request | Preferred reports out-of-section object; class and ordinary report absent reusable spelling | Out-of-section object | Ordinary diagnostic, no destination created |
| 192 | 34-byte request | All report out-of-section object | Out-of-section object | Same diagnostic, no destination created |

On the one-byte long request, the original has 2,049 bytes; the split body has 1,424. The preferred body returns 5,505 restored bytes and loses the initial-object check; its version repair reports ambiguous placement. The ordinary split writer returns 4,880 bytes and reacquires the five original page sizes before its checked finish rejects the write. The selected complete output SHA starts `78b9196a`. An earlier exploratory harness paired a supplied `--output` flag with empty Options and consequently wrote to its own input. Its post-write bytes were excluded and all fixture claims above were rerun on immutable-by-test originals with the actual destination configured. [Original/output hashes and full stage results](controls.json)

## Full costs and proof reduction

The unchanged normal command imports 146 modules, 34,613 physical Lean lines and 343 direct project edges. For the public proofs below, each count includes the entire transitive source closure, SDK imports excluded. [Source and facet hashes, direct imports and exact root totals](proof.json)

| Kernel scope | Modules | Physical lines | Direct edges |
|---|---:|---:|---:|
| File chooser, including preferred/class | 148 | 34,715 | 345 |
| Parsed runFlags and file chooser | 150 | 34,792 | 348 |
| Split-body source reduction alone | 151 | 34,824 | 349 |
| Parsed runFlags, chooser and split-body reduction | 154 | 34,934 | 353 |
| Executable main plus chooser | 153 | 34,881 | 352 |
| Executable main plus chooser and split-body reduction | 157 | 35,023 | 357 |
| Existing FORCE AllClassRoute with the shorter compiled proof | 150 | 34,820 | 349 |
| Main with successful setup, reached file and split-body reduction | 158 | 35,060 | 358 |
| Main plus both chooser proofs and split-body reduction | 162 | 35,299 | 364 |

Specializing static flag lookups before unfolding the large IO continuation changes the unforced boundary from 87 to 89 physical proof lines, reducing its public interface from 96,558,432 to 18,185,360 bytes. The same change on the matched prior FORCE theorem adds one line (55 to 56) and reduces 96,633,792 to 19,629,640 bytes. The two reduced interfaces together are 37,815,000 bytes. These are compiler artifact measurements, with identical theorem statements on each comparison. They do not reduce the runtime implementation. The prior downstream FORCE proofs retain their separately [verified existing interfaces](../public-force/); this experiment re-elaborated the five modules leading to AllClassRoute. [Exact unforced comparison](direct-recovery.patch) · [Exact FORCE comparison](compact-force.patch)

Replay with the same Lean 4.29.1 SDK and flat, authenticated normal product source/facet directory:

```sh
python3 replay.py /path/to/lean/bin /path/to/normal /path/to/main.json.gz --compare --controls
```

The replay authenticates all 146 normal sources and four facets each, binds actual project imports, compiles the research modules with warnings as errors and 200,000 heartbeats, checks the kernels, audits all research declarations for standard axioms and checks the complete independent fixture matrix. The optional comparator reconstructs previous FORCE sources at recorded project hashes. No second native build is needed. [Replay](replay.py) · [Declaration audit](Audit.lean) · [FORCE audit](ForceAudit.lean)
