# Shared SONAME and NEEDED roles on the joined production source

The executable meaning of a SONAME change comes from the last SONAME in each of two ordered lists of dynamic string declarations. One reader elects the section-linked table and its string pool. The other reads PT_DYNAMIC and maps DT_STRTAB and DT_STRSZ. The registered GNU version readers independently elect their own tables, pools and names. A version definition and an old SONAME may share a string index. Editing the dynamic row can preserve the version name while changing the SONAME. Replacing the bytes at the old index can change both. [Readers](changed/VersionInputs.lean) · [actual role interpretation and license](changed/SonameProjection.lean) · [linked and runtime version observations](changed/StoredSonameSource.lean)

The ordinary production source is `5dfb78bf446ad9af39fbd4bf287079a4358551de` on Lean 4.29.1. Its public stored-string writer uses one source plan for SONAME and NEEDED. Both callers consume the same certificate for the section and runtime string lists. Adding NEEDED prepends a new declaration. Updating an existing SONAME changes its last declaration. The latter also observes the exact numeric rows of each file-selected table. [Stored SONAME](changed/StoredSonamePlan.lean) · [NEEDED addition](changed/NeededAction.lean) · [NEEDED removal](changed/RemovalAction.lean)

| Source-qualified endpoint | Actual conclusion | 5a research lines | 5df research lines |
| --- | --- | ---: | ---: |
| Fresh SONAME | Ordinary argv and publication action, allocated bytes, ordered references, registered relocations and GNU definition observations | 3,729 | 3,721 |
| Stored SONAME | Ordinary argv and publication action, licensed row assignments, last-winner observations and independently retained GNU definitions | 1,523 | 1,542 |
| Matching SONAME | The pure command returns the original bytes when each role selects the requested present value | 16 | 16 |
| Stored RUNPATH | Actual pure class setter appends RUNPATH on its pathless AArch64 family and preserves elected symbol names | 137 | 137 |
| Four-root union | Distinct imported research modules | 4,420 | 4,439 |

The two publication laws include the actual input-read and argument-resolution IO conditions. They compute the write action on the same output as the pure setter. A later filesystem error, permissions or reader behavior outside the registered observers requires its own model. The fresh witness currently requires a common source role interpretation and version contents; the stored witness permits different section and runtime meanings. The identity premise checks `some text`. Absence and present-empty therefore have different behavior. [Shared publication](changed/SonamePublication.lean) · [fresh source obligations](changed/AllocatedVersionRoles.lean) · [5a contracts and frozen comparator](../README.md)

On 5df the four-root union has 63 research files, 90 production files (26,284 physical lines) and two external Cli files (1,778). That is 32,501 physical lines in total, 45 above the 5a union. Adding both raw NEEDED proof roots brings the research subtotal to 65 files and 4,599 lines, and the overall total to 32,661. These counts include executable and proof source. The ordinary binary uses the production code. [Compiler-selected dependency inventories](bindings.json.gz)

The shared action certificate records the two interpreted string lists and the target view. Its public fields omit the specific reopened DYNAMIC mapping that the earlier dedicated SONAME certificate carried. The stored version checker now computes that mapping separately before interpreting GNU definitions. This accounts for a real integration cost. Exposing the actual elected row and pool from this one shared qualifier is a concrete candidate for a smaller union. It needs to preserve both raw NEEDED actions and both different-root SONAME observers on the same cases. [Shared role certificate](changed/SonameProjection.lean) · [runtime version consumer](changed/RuntimeVerdef.lean)

The finite controls use ordinary ARMhf and s390x libz files and controlled variants. Fresh allocation succeeds on the two unmodified DSOs. The writable or zero-fill pool, live cache-note and overlapping relocation cases preserve their refusal sentinels. The stored cases exercise a duplicate last SONAME, present-empty, absent, identity, and independently changed section/runtime version roots. The source-qualified proofs and the ordinary executable are checked separately. This rebind covers the four named contracts and the recorded executions. The broader upstream suite and foreign-loader behavior are separate evidence. [Verification and reconstruction](replay.py)

A separate source-only witness consumes the actual identity theorem. The original ARM file and a present-empty variant establish exact byte identity on matching requests. A missing SONAME with the same empty request fails that identity premise, and the ordinary command installs an empty SONAME, changing the output hash. A duplicate whose last occurrence differs from the request also fails the identity premise. The path caller has an ordinary positive at stored index 1508 and an index-conflict refusal that leaves the destination intact. [Identity witness](IdentityWitness.lean) · [four identity outcomes](identity-controls.json) · [path controls](path-controls.json)

To reproduce the strict proof and inventory against a built checkout at the cited production revision, run the following from this directory. The optional shared core argument accepts the source and compiler facets of the seven hashes in the receipt. Omitting it rebuilds all 65 research modules.

```sh
python3 replay.py --sdk "$LEAN_SDK" --production "$PRODUCTION" --out "$NEW_DIRECTORY"
```

To reopen the same foreign files, add `--fresh-cases` and `--stored-cases` with the generated TSV paths. The stored fixture generator accepts the two pinned libz files, the actual production editor and a new output directory. [Stored generator](stored_cases.py) · [fresh experiment and fixture recipe](../../README.md) · [compiler and ordinary command receipts](receipt.json)

The fresh fixture generator and expected records live on the earlier immutable controls commit. A checkout containing only the proof branch can materialize the two original files without creating a second checkout. The destination here must be a newly created directory.

```sh
controls=research/production-cli-parity/foreign-soname/fresh-allocation-controls
mkdir "$NEW_GENERATOR"
git show "a4c2818197c263b4946b042bbbb687e7571229f0:$controls/cases.py" > "$NEW_GENERATOR/cases.py"
git show "a4c2818197c263b4946b042bbbb687e7571229f0:$controls/expected.json" > "$NEW_GENERATOR/expected.json"
python3 "$NEW_GENERATOR/cases.py" --editor "$PRODUCTION/lean/.lake/build/bin/patchelf" \
  --arm "$ARMHF_LIBZ" --s390x "$S390X_LIBZ" --out "$NEW_FRESH_CASES"
python3 stored_cases.py --editor "$PRODUCTION/lean/.lake/build/bin/patchelf" \
  --arm "$ARMHF_LIBZ" --s390x "$S390X_LIBZ" --out "$NEW_STORED_CASES"
```
