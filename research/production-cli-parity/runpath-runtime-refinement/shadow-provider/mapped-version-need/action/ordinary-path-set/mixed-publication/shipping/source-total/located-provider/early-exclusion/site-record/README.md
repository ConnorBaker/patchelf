# Keep each provider reference with its request and pool

The trial replaces the three parallel arrays in 87a36c086's `OccurrenceMaterials` with one array of `ProviderSite`. Both actual consumers use it. Each element carries the elected old index word and pool, the requested provider bytes, and either a physical string-pool span or a virtual span to resolve in the elected layers. This removes a representable truncation error and reduces compiled Lean IR. The measured public source has exactly the same number of lines. Keep 87a frozen as the reference. The patch is an unselected research comparison.

## What changes for the two callers

* `occurrenceMaterials` attaches each origin at the push that creates its reference. The linked, canonical runtime/linked, and mapped role/requirement loops visit the same references in the same order. `neededFields` can append directly to the running array. Separate origin replication/concatenation and the final unzip disappear.
* Standalone `occurrencePlan` projects indices and goals once each for the existing shared `planPathIndices`. It retains the old first-NUL/counted distinction and the same source-resource theorem with the two projections. This adapter still traverses the array twice.
* `mixedPathPlan` resolves the elected origin of each entry once and checks each paired spelling. The complete origin walk precedes the spelling guard, preserving priority for a later mapping error. It resolves virtual origins even when a coincident linked pool has equal bytes. It projects the goal vector once before trying path choices. The old two zips in its guard and one zip per viable pair of path choices disappear. The physical write selection, traversal order, overlap policy and fallback remain those of the common planner.

`Unpaired.lean` demonstrates an *internal value* with two references and only one goal yielding one checked triple. With zero origins the historical guard reports success vacuously. The public constructor has no input port for injecting those arrays. This does not identify an ELF that 87a misedits. `Aligned.lean` proves all three projections have equal lengths for every value of the new structure. An incorrectly supplied origin remains representable. The type preserves association and multiplicity; it does not certify origin provenance.

## Whole caller and controls

Both variants have 144 imports including Main (33,470 physical lines, 337 direct project edges). The actual source-qualified `OriginalCommand` closure has 221 modules, 38,288 lines and 466 edges in each. `NeededSpelling` moves from 227 to 226 lines and `MixedPathSpelling` from 133 to 134. The full source grows by 29 bytes. Across all 144 Main modules the serialized Lean IR shrinks from 19,535,208 to 19,516,944 bytes (−18,264); summed primary interfaces grow by 6,184 bytes. Neither number measures resident heap or native code. No new theorem module enters the public closure.

The 87a baseline matches all 221 f71679a0c source/interface hashes, including the twelve rebuilt source-reverse dependents. The candidate strictly rebuilds all 29 transitive source dependents in the same graph. Both `OriginalCommand` kernels pass. No native candidate build or loader run was performed.

Ten original ELFs gave the same ordered material records (including origin kind, elected coordinate/length, requested bytes, field offset and old index) and identical complete standalone occurrence schedules or errors. This includes multiple occurrences at a single physical origin, 41-byte versus 64-byte pools, and pairs of equal 64-byte pools at distinct physical offsets 4096 and 20480. Forty complete mixed writer calls on the same sources matched byte-for-byte on 28 successes and matched the error string on 12 refusals. The unmodified public source certifier admitted the same 16 of 20 inputs. The normal literal Main returned the same status, diagnostics and complete destination on all 20, including two preserved refusal sentinels. The other two uncertified public successes occur on `occupied-equal`, which the stronger source qualifier declines. These results provide an actual rebind of the source theorem and a finite comparison; they do not give a universal equality of the two historical implementations.

We timed the two actual planners after role election with IO-dependent arguments/results to ensure evaluation occurs between clock reads. Lean 4.29.1 VM, ten measurements per planner/fixture/tier, four blocked runs in old/new/new/old order while other builds were active. Median microseconds:

| Source and operand | occurrence old | occurrence trial | mixed old | mixed trial |
|---|---:|---:|---:|---:|
| single, VER_2 | 9138 | 4544 | 26806 | 13393 |
| single, not-mapped.so | 7795.5 | 4536 | 11576.5 | 7589.5 |
| duplicate, a | 4043 | 4174 | 12900.5 | 14806 |
| held-equal, VER_2 | 12811.5 | 9230 | 48726.5 | 32486.5 |

The duplicate-operand case regresses in this sample. Timings vary substantially and do not establish a general speedup. Raw order and samples are in timings.tsv.

## Replay

Supply the pinned Lean 4.29.1 bin directory, the repository, and a complete source/compiled public tier for f71679a0c (its parent replay documents artifact recovery). Run:

```sh
python3 replay.py "$LEAN_BIN" "$REPO" "$BOUND_87A_TIER"
```

The warm replay verifies that exact donor, applies the two-file patch to copied sources, rebuilds the changed reverse cone, resolves every selected import, runs the kernel and regenerates the ten original ELF inputs from the archived upstream-derived seed. The optional `--built` verifies the recorded reverse rebuild in place of compiling it again. The shape examples, both reporters and timing driver are unimported evidence files. No original inputs are modified.
