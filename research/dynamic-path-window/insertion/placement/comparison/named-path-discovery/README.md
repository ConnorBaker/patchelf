# Source-qualified path meaning and target discovery

This separate successor to the committed [named-schedule primary](../named-schedule/README.md), base `f933248`, proves requested ordered path meaning through the actual emitted runtime reader. It preserves the primary evidence and original selected writer/archive. The independently compiled optional catalogue has 212 modules; the [independent seal](evidence/optional-verification.json), [ordinary two-step replay](evidence/independent-ordinary.json) and [five coherent controls](evidence/coherent212-controls.json) pass.

## Three different results

1. [GeometricSourceAdmission](sources/GeometricSourceAdmission/GeometricSourceAdmission.lean) derives the primary source mask's acceptance and actual header/PHT/elected DYNAMIC address from the existing placement conditions and source interval geometry. Its geometry observes the header, every program kind and every program address. It requires no future target/check success.
2. [NamedPathMeaning](sources/NamedPathMeaning/NamedPathMeaning.lean) derives actual source-discovered construction and requested `placedEntries` on the output from the existing conditions alone. This intermediate reader receives source-produced byte order, DYNAMIC offset/fuel and pool coordinates; it does not rediscover them through the target header.
3. [TypedGapInsertion.construct_runtime_meaning](sources/SourceRuntimeEntries/SourceRuntimeEntries.lean) (module `SourceRuntimeEntries`) closes that discovery gap for a bounded family; it is distinct from the historical `GapInsertion.construct_runtime_meaning`. Existing `PlacementConditions true`, full-table source geometry and a source numeric pool-end bound imply actual source `runtimeEntries`, raw construction, the front-door `readBoundary source >>= construct` result, and actual `runtimeEntries target = pathMeaning (some (mode,path)) old`. Target header/PHT, LOAD validity and uniqueness, mapping, DYNAMIC selection/prefix, pool and CStrings are derived. No target reader/check/WP premise appears.

The third theorem uses reuse=true. Its additional bound is `rx.address + rx.fileSize + requestedPoolSize ≤ 2^64`. [FullTableSourceGeometry](sources/FullTableSourceGeometry/FullTableSourceGeometry.lean) checks source `phoff ≥ 64`, the final scalar fields, complete new DYNAMIC and pool byte intervals against the ELF header and whole program table. These are conservative realization/profile restrictions. They are not universal ELF validity or necessary alias exclusions. Placement conditions still inherit the existing `scalarResources`, source role selections, alignment/gap and numeric resources; the result does not replace that profile with universal source usefulness.

## Meaning and context

`DirectSpecification.EntryMeaning` observes a tag, optional decoded text and scalar. Its scalar is zero for text-bearing entries and tags STRTAB(5), STRSZ(10), VERNEED(0x6ffffffe); other nontext scalars remain observed. `pathMeaning` is the existing ordered Some(mode,text) action, independent of placement. Actual runtime discovery and pool mapping strengthen the operational connection, but equality of this projection alone establishes neither retained version/relocation consumers nor full loader semantics.

The source is read through `DirectBoundary.readBoundary`. The theorem does **not** claim `readBoundary target` or full target Boundary/section/hash/version interpretation. Its actual target reader is `runtimeEntries`. The placed-reader result above is kept separate from this self-discovering result. Header/e_entry retention, protection and contextual use obligations must be checked against the contract actually asserted; the normal public certifier's success is not itself proof of every stronger observer.

## Source-family controls

The source-only controls evaluate the real placement proposition and both geometry predicates, not future output acceptance. They distinguish restricted selected-column geometry from full-table geometry:

| Source, request RUNPATH `xxxxxxxx` | Existing conditions | Pool bound | Selected geometry | Full-table geometry | Primary source mask |
| --- | --- | --- | --- | --- | --- |
| Ordinary input | true | true | true | true | true |
| GOT/stack-p_paddr overlap | true | true | true | false | true |
| Equal GOT/DYNAMIC-address overlap | true | true | false | false | true |

The equal-value cases demonstrate that disjointness is sufficient, not necessary. The full runtime theorem intentionally excludes the stack alias even though the weaker elected-column result admits it. The primary [header-alias and resource refusals](../named-schedule/cases.json) remain separate controls. They must not be recast as universal ABI invalidity. The [coherent212 seal](evidence/coherent212-seal.json) checks ordinary source qualification and actual ordered runtime equality on ordinary RUNPATH, Some-empty, RPATH and the excluded-family stack alias. The last demonstrates sufficiency rather than necessity; it does not make the stack alias satisfy full-table geometry. The actual IO fixture checks are finite executions, not kernel reduction of complete input files.

## Reproduction

Keep this directory beside `named-schedule` and `typed-program-rows`. [sources.json](sources.json) describes 28 overlays over the original archived 185-module bundle: twelve local optional sources and sixteen unchanged relative references to committed dependencies. It selects the coherent `NamedScheduleSuccess`436 / `NamedPayloadSchedule`badb worker only here. The primary652 worker is unchanged. The tested mixed import also succeeded; coherent selection is for one-worker provenance, not a demonstrated Lean rejection.

Build the unchanged insertion archive first as documented by the [primary reproduction](../named-schedule/README.md). Then run:

```bash
python3 build.py --parent-bundle /path/to/extracted-original-parent \
  --parent-build /path/to/verified-original-parent-build --evidence . \
  --lake /path/to/pinned/lake --mathlib /path/to/mathlib4 --diagnostics
```

The two build scripts are byte-identical reused support. Root ran this exact repo-copy command from the original185 parent: [all212 modules and joint audits passed](evidence/root-repo-build212.json), with33 affected fresh and179 source-transitive-identical reuse. [All28 source/dependency paths](evidence/package-path-audit.json) and a [new-leaf wrapper smoke](evidence/portable-build-smoke.json) were independently checked. They check explicit parent/source/artifact pins and compile the complete affected closure; actual transitive bindings are audited. The incremental verifier instead starts from consistent primary201 and rebuilds every source-reverse dependent: fourteen fresh and198 whole-transitive-source-identical modules. The [result](evidence/optional212-result.json) and [compressed original audit](evidence/transitive-audit.json.gz) are separate from replay. Decompress with `gzip -dc evidence/transitive-audit.json.gz`; its uncompressed SHA is in the independent seal. No project binaries are shipped. The [independent cost seal](evidence/cost-seal.json) separately confirms exact source counts and contract qualifications.

For a small ordinary-source replay, use the exact source fixture already in the primary package. From the pinned mathlib working directory, set `LEAN_PATH` to the new build's `olean` directory and use the pinned `lake` to run these explicit source files:

```bash
LEAN_PATH=/path/to/optional-build/olean /path/to/pinned/lake env lean --run \
  /path/to/named-path-discovery/sources/FullGeometryMain/FullGeometryMain.lean \
  /path/to/named-schedule/fixtures/ordinary.elf xxxxxxxx
LEAN_PATH=/path/to/optional-build/olean /path/to/pinned/lake env lean --run \
  /path/to/typed-program-rows/sources/TypedRunInsertion/TypedRunInsertion.lean \
  /path/to/named-schedule/fixtures/ordinary.elf /fresh/target.elf runpath xxxxxxxx
LEAN_PATH=/path/to/optional-build/olean /path/to/pinned/lake env lean --run \
  /path/to/named-path-discovery/diagnostics/RuntimeMeaningMain.lean \
  /path/to/named-schedule/fixtures/ordinary.elf /fresh/target.elf runpath xxxxxxxx
```

The [three repo-copy commands passed](evidence/repo-copy-replay.json) on root-built212, preserving the source hash and producing exact target `e59f6384…`. The first prints the source conditions and the two distinct geometry predicates; the final probe reads actual source and target entries and checks ordered equality. Its 22-line source and [audited build record](evidence/runtime-meaning-probe-record.json) are extra diagnostic support, outside the212-module catalogue. Use a fresh output path, preserve input hashes, and keep the exact request. The historical producer/control commands in raw JSON are provenance; the commands above take explicit paths rather than relying on private staging directories.

## Decision and next obligation

This is added semantic coverage, not a whole-concision result or production migration. [Generated exact-source costs](evidence/optional-source-cost.json) count the entire optional catalogue at +776physical/+743nonblank against primary201. Eleven added files contain824/791 lines; the coherent27/23 wrapper replaces75/71, producing that net increase. The same named runtime-meaning observer cone grows to164modules/18,103physical/16,476nonblank versus the older scalar observer146/16,872/15,368; the profiles differ, so this is not a source-domain-equivalence claim. The optional worker also adds95/87 lines to the selected-query cone through its dependencies. The separate contextual three-file120/116 result is not imported by the self-discovering endpoint. All inherited runtime/proofs/drivers remain charged; external verification/support is reported separately. There is no source/API retirement credit.

The next aim is full public useful checked insertion. A retained real lookup through the target's own GNU_HASH/SYMTAB/STRTAB selectors is an appropriate discriminator only if connected to actual `readBoundary`/certify integration and preserving symbol identity/version. Header/e_entry, other protections, relocation referents, section relationships and cleanup remain visible obligations. Request-independent path meaning and realization bounds stay separate. Do not restart the scalar-row comparison or infer full ELF/ABI/loader adequacy from this bounded runtime projection.
