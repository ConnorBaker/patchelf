# Choose the version observations a RUNPATH write must retain

A fresh RUNPATH write can preserve every selected relocation name while changing the version index used to bind that name. In the one-word apt counterexample, the first JMPREL ordinal stays 3 with its original name, but the actual masked version halfword changes from 0 to 9,216. This caller makes that version observation an explicit choice. Its ordinary `names` entry preserves the existing command behavior, and its `eager` entry also preserves eager version-index reads. [Original source and two emitted layouts](../eager-versym/alias.json) · [Actual shared setter](RelocationChoice.lean)

## Meaning and realization

`EagerVersym.useful` takes the independently readable source roles and either stored- or fresh-placement resources. It proves that the actual setter returns a result whose emitted bytes satisfy all four observations below. `sound` proves the same effect for every success. [Public effect and theorems](EagerRunpath.lean)

1. The selected runtime RUNPATH equals the request bytes; the ordered nonpath string references and names of the runtime-associated, section-declared symbols are retained.
2. The policy-elected ordered MAIN and JMPREL ordinal/name lists are retained. The executable chooses the existing AArch64 ABI value-equation name policy.
3. Both source and output independently decode the same complete typed rows for each role, preserving occurrence order, site, raw ordinal, relocation type and explicit signed addend.
4. The source-rooted eager version projection agrees. An absent VERSYM stays absent. For a present table, the source and output agree on the ordered ordinal/masked-index pairs after MAIN's RELACOUNT prefix and across eager JMPREL. [Scheduled halfword interpretation](EagerVersym.lean) · [Projection scope and actual glibc phase evidence](../eager-versym/README.md)

The meaning contains no chosen string index, mode of allocation, file offset, copying policy or address of the version table. The source *resource* for this realization includes disjointness between that branch's write intervals and each elected two-byte file-backed version read. All range and halfword observations come from the actual ELF readers. The proof derives the emitted role election from the source table bytes, the selected branch's write frame and the existing theorem on its appended DYNAMIC input. Successful source and target version readings then follow from the source schedule. No future output or acceptance check occurs in the additional source qualification. [Halfword source bounds](EagerVersionCells.lean) · [Schedule and byte transport](EagerVersionRetention.lean) · [Source-to-emitted role election](EagerPlanGeometry.lean)

Both policies use one `setWith` choice over the existing stored and fresh constructors. It tries the stored branch first; after refusal it tries the fresh branch with that branch's own source footprint. `Ready` accepts an optional source guard. Its default reduction and the old command body agree for every source and request, including errors. A second all-input equality compares the refactored source observer against its exact earlier definition. The checks rename the earlier observer's namespace solely to import both bodies together. [Source conditions and useful success](RelocationUseful.lean) · [Comparison theorems](comparison/SetDefault.lean) · [Observer equality](comparison/EagerScheduleEq.lean)

## Evidence and limits

The source-only executable constructs the actual `Ready` type consumed by the theorem before invoking either writer. It constructs both placement alternatives on unmodified apt. The controls invoked both normal CLI profiles on eight source/request pairs, independently read all four observations in the emitted bytes, and tested existing destination sentinels on refusal. The two profiles produced identical bytes for the five pairs accepted by both. [Source Ready builder](EagerReadyMain.lean) · [Eight proof-producing source runs, sixteen actual setters, and complete readbacks](review.json.gz)

| Source and request | Names-only | Eager |
|---|---|---|
| Unmodified apt, missing `$ORIGIN/lib` or stored `libc.so.6` | succeeds on both | succeeds on both |
| Redirect VERSYM to 3700, missing text | emits a changed masked version index | refuses before writing |
| Same source, stored text | succeeds | succeeds and preserves all halfwords |
| Redirect VERSYM to 3712, missing text | succeeds and retains all 54 version reads | refuses because the unchanged NUL byte overlaps the write |
| Unmapped symbol ordinal in a counted RELATIVE row | succeeds | succeeds |
| Identical row with RELACOUNT zero and VERSYM present | succeeds; VERSYM reading fails on both files | refuses |
| Same uncounted row with VERSYM absent | succeeds | succeeds with observed absence |

The 3712 case demonstrates the strictness of a physical disjointness resource: different permitted source conditions could recover that preserving write. These changes to apt are synthetic and were interpreted as ELF files. The independently built native fixtures establish selected glibc 2.39 execution behavior under their explicitly elected phases. Neither the RUNPATH proof nor these file observations simulate provider resolution, process memory, loader errors, lazy dispatch or all architectures. [Prior native experiments](../eager-versym/binding.json)

## Source cost and reproduction

| Unique project source closure | Modules | Physical | Nonblank |
|---|---:|---:|---:|
| Generic names-only theorem and CLI before this change | 187 | 20,287 | 18,400 |
| Eager useful theorem | 193 | 20,650 | 18,721 |
| Two-profile CLI including useful theorem | 194 | 20,667 | 18,737 |
| Two-profile CLI and literal source Ready driver | 195 | 20,708 | 18,776 |
| Both earlier public roots plus both new executables | 196 | 20,722 | 18,790 |

The strengthened theorem/CLI costs 380 additional physical lines against the previous joined theorem/CLI. Within the same default command behavior, the ordinary CLI alone grows from 19,515 to 19,545. These are complete compiler-derived project-source counts, including erased proof code. There is no whole-port or production code retirement. [All root unions and accounting](cost.json) · [Exact verification and source-reverse scope](checked.json) · [Prior generic source authority](../runtime-relocation-query-policy/README.md)

On the frozen generic parent the selected 15 new/rebuilt modules passed 142 owned standard-axiom audits at 200,000 heartbeats without warnings. All 2,546 actual transitive bindings matched, as did all selected ancestors reused in the final roots. The build captures the 6,351 available project artifact bindings at their respective compilation stages. [Original bindings](all-bindings.json.gz) · [Compiler dependency graph](compiler-dependencies.json.gz) · [Source pins](sources.json)

Run from this directory with the repository containing the frozen generic parent and its ancestry. A matching parent imports directory lets the builder reuse 181 of the 196 project modules; without it the builder compiles this elected source closure. The owner compiled the fifteen selected modules on the verified parent, as recorded in the binding receipt. The portable builder was separately exercised through its source-planning boundary. Its source-only `--prepare-only` pass independently reconstructed all 196 files and selected exactly the expected 15 fresh modules.

```sh
python3 build.py --repo "$REPO" --lake "$LAKE" --mathlib "$MATHLIB" --out "$BUILD" --parent-imports "$PARENT_IMPORTS"
python3 replay.py --lake "$LAKE" --mathlib "$MATHLIB" --imports "$BUILD/imports" --out "$OUT"
python3 comparison/check.py --lake "$LAKE" --mathlib "$MATHLIB" --imports "$BUILD/imports" --original-choice "$BUILD/parent-source/RelocationChoice.lean" --out "$OUT"
```
