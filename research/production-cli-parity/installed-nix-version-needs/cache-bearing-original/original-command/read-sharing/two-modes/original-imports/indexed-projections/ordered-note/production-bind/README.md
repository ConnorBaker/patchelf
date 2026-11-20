# Use the production version check at the cache-mode command bind

This is an isolated research comparison against the source and compiled prefix of 45f65e969b0933dd396225a58e2617573d080d0e. The normal product is unchanged. No validity, ABI or parity decision is implied.

After cache compaction and the fitting edit have elected a source and an emitted PathNameSource, historical withPair obtains CacheVersions.Readings. Its only consumer, publishPair, immediately calls Readings.check. The alternative calls marked (PathVersionNeeds.check src s (emit src ws) t) at that bind and passes the equation to publishPair. The production reader checks linked and per-mapping ordered version requirements and relocated import bindings. The rest of the qualifier, artifact bytes, NOTE, object, relocation, literal publication and validation conclusions retain their old types. No second runtime version matcher is introduced. Two unused imports of VersionCheck must be removed, including one in CacheModeGuards, for its incoming proof cone to disappear.

## Acceptance and diagnostics

In the comparison graph, versionBind_le preserves any successful version bind and subsequent proof-dependent continuation. withPair_preserves is stronger. For every producer, pair callback, file, destination, request and successful old result, the full new withPair produces exactly that result. originalSet_preserves specializes to the actual public qualifier, including both modes. oldSource_useful uses the *historical* originalSet.isOk predicate and concludes actual new success, literal public publication, validateBytes, retained NOTE, original election and full MappedPathSet.check. The proof pattern holds shared prefix computations fixed and uses proof irrelevance after the stage. Its axioms and strict compiler diagnostics are recorded in bridge-final.log. The side-by-side test generates renamed copies of the changed publishPair and withPair to import both sets of declarations into one kernel environment.

The new qualifier itself inspects an emitted file. Its successful-result theorem, under the new qualifier's own isOk, cannot serve as independently useful source applicability. The old-source corollary supplies a sufficient historical domain. No converse, equivalent errors, new arbitrary source classification, or whole-loader guarantee follows.

The duplicate spelling fixture changes a provider index from 486 to 609 while still denoting libc.so.6. It has five page worlds, two roles per world and 47 imported uses per role. The old certificate reports changed linked VERNEED provider index. The production check succeeds. Changing only the duplicate spelling to libX.so.6 yields retained version requirements changed from the production check and the same provider-index diagnostic from the old certificate. versionContinuation_eq also proves that the entire later version continuation has exactly its former result, including its diagnostic, whenever the historical version stage succeeded. The two equivalent ELFs were executed, and the negative was only read. All three fail the earlier cache/fitting resource step of *both full qualifiers* in both modes. They distinguish the version bind, not new full-command admission. Native hashes, generator and successful direct-replay controls are tracked at 117233021 under indexed-projections/ordered-note/duplicate-provider.

## Source cost

Counts include imported project sources and the pinned lean4-cli, including metaprogramming imports. Both full public cones use the frozen full-fitting source wherever the earlier public and later lower certificate ledgers share a module. These are not the counts of the older 370-module publication. Source and exact direct import bindings are in selected.json.gz. Costs are module, physical line, nonblank line and byte counts in costs.json.

| Scope | Old | New | Physical difference |
|---|---:|---:|---:|
| Public originalSet qualifier | 370 / 49,949 | 360 / 49,258 | −691 |
| Public literal_of_source theorem | 371 / 49,962 | 361 / 49,271 | −691 |
| Actual file witness | 371 / 49,965 | 361 / 49,274 | −691 |
| New public theorem plus retained original VersionCheck cone | 371 / 49,962 | 371 / 49,959 | −3 |
| Same retained cone plus independent versionBind_le | 371 / 49,962 | 372 / 49,982 | +20 |

The operational change removes three physical lines across its three source files. Ten modules leave the literal caller import cone. If both complete old and new public implementations remain as distinct source blobs, the union is 374 / 50,094, 132 lines above the old public proof. The comparison-only historical acceptance proof and its standalone stage lemma are 74 and 23 lines respectively. Replay generates another 83 lines of renamed declarations to place both versions in the same Lean environment. The 23-line paired success and error lemma is a separate root. The 74-line theorem does not depend on it. No repository-wide retirement or runtime improvement is claimed.

## Replay

Use Lean 4.29.1. Supply an exact 45f65 source/facet donor with src/ and lib/ subdirectories. The full-fitting rehydrator's src/ includes the later public source files. The replayer verifies the selected sources and their direct import hashes, freshly builds the same 52 old public modules above the frozen lower prefix, and rebuilds all six changed or downstream modules even when a downstream .olean digest happens to agree. It then compiles and kernel-checks the alternative and the historical acceptance proof. The work directory must be fresh.

    python3 replay.py --donor DONOR --sdk SDK --work OUT

For the large originals, use cache-bearing-original/fixture-inputs/recover.py with a new destination. CompareWitness.lean calls the actual originalSet, writes its actual returned bytes and checks the source is unchanged. Supply mode, cached input path, request file, a simple nonempty destination string, and an independent output file. Use LEAN_PATH=OUT/old:DONOR/lib and OUT/new:OUT/old:DONOR/lib respectively. Compare the files and verify their hashes against indexed-projections/public-cases.json. The comparison runner exercises the same function as CacheModeWitness and allows each run to provide an independent output file. The native SET program and its whole suite are outside this change.

    python3 cases.py --sdk SDK --build OUT --donor DONOR --inputs INPUTS --expected indexed-projections/public-cases.json --out CASES

The duplicate-provider version-stage replay is the pinned upstream proof fixture in this research history. EarlyRefusal.lean can be run under each built graph on the generator's original, same and different files to reproduce the twelve whole-qualifier refusals separately.

Eight literal public runs completed on both authenticated cached originals. In each mode the old and new output files were byte-identical to one another and their recorded production reference hash. The CLI returns 8,456,969 bytes with hashes ec09cdeb (plain) and e7ebbbc0 (force). The library returns 11,122,225 bytes with hashes d18f4755 and c19fc4a5. Each run re-read the input after writing its independent comparison file. These cases establish nonvacuity for the historical public source domain. Wall times in public-results.json are concurrent interpreter measurements and are unsuitable for a speed comparison.
