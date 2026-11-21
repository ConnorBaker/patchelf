# Independent review of shared package realization

Reviewed commit `5d12fa071` on Lean 4.29.1. Each column below uses one compiled 027b structural tier with its own augmented `Stored` module. Both file applications were independently compiled with the same corrected 31-line driver sources in both columns. I traversed `lean --deps` from the actual roots and counted each reachable project source once. The final 59-entry union matched the published source hashes, interface hashes, dependency edges and line counts. The historical and final structural subgraphs matched all 52 and 51 published entries respectively. Two alternate application entry points are counted together as source inventory and executed separately. [Historical bindings](../wire-validity/final.json) · [Shared bindings](../shared-realization/all.json) · [Historical driver bindings](../shared-realization/prior-all.json) · [Traversal](../../graph.py)

| Roots | Historical modules / lines | Shared modules / lines |
| --- | ---: | ---: |
| Both typed constructors | 26 / 4,965 | 25 / 4,927 |
| Plus unconditional tag decoding, retained query and number of writes | 28 / 5,013 | 28 / 5,000 |
| Plus both file applications | 31 / 5,044 | 31 / 5,031 |
| Both source-qualified structural clients and their dependencies | 53 / 15,230 | 52 / 15,192 |
| All preceding roots together | 58 / 15,309 | 58 / 15,296 |
| Including the one-time comparison | 58 / 15,309 | 59 / 15,329 |

The union saved 13 lines among continuing clients. Carrying the 33-line comparison adds 20 lines over the historical union. The historical executables also totaled 31 lines, although their tag-only driver failed on an admitted output. The comparison proves equality of the stored row interpretation, plan and selected index. Its statement does not compare complete file I/O or structural-validation domains. [Comparison](../shared-realization/Comparison.lean) · [Source changes](../shared-realization/shared.patch)

**Raw encoding and identity.** The generated AArch64 DSO uses independently backed string tables. The mapped reader sees `libpkgdep.so`, the linked reader sees `zibpkgdep.so`, and both see the original `$ORIGIN` path. The changed file differs at byte 65,248 only, promoting RUNPATH (29) to RPATH (15). The loader returned 37 before and after the edit. Reapplying either constructor returned the identical file. On the second split fixture, setting `Z` changed the original scalar (15,72) to (15,73), at byte 64,944 alone. With both 73 and 328 spelling `Z`, current (29,328) became (15,328) by changing byte 64,936 only. Current (15,328) stayed byte-identical. Diverging last-path spellings in the DSO yielded the tag-only refusal `final original path occurrence has another spelling or is absent` and stored-index refusal `no licensed common stored path index`. Both final applications preserved the destination sentinel on these construction refusals. [DSO generator](../../independent-readers/fixture.py) · [Index fixture](../retained-index/fixtures.py) · [File applications](../shared-realization/ApplyFile.lean)

The separate 29-line review client proves byte identity for every qualified original with zero RUNPATH rows. The stored constructor additionally requires a current path index, the requested spelling in both pools at that index, and admission of that current plan with the requested retained spans. The proof uses the actual first-choice rule, selected output and tag-word count. The same source passed `leanchecker` on both tiers with only `propext`, `Classical.choice` and `Quot.sound`. Adding it to both columns costs 29 lines apiece. [Byte-identity clients](Identity.lean)

**Retention and validity.** The 25-line diagnostic runs the existing `noRuntimeCache` reader, enrolls its complete original trace in the stored constructor, reopens that observation, tests the tag write license, evaluates default validation on the original and both returned images, and calls both executable structural qualifiers. Equal-role and split controls preserved the trace and passed all three validations. On the equal control both structural qualifiers succeeded. On split the stored qualifier succeeded and the tag-only qualifier returned `original package roles`. Its executable source qualifier requires equality of the original reader arrays. The separate declarative `validatedOriginal` accepts explicit metadata, write-licensing and projected-row premises. The shipped older retained diagnostic needs one extra wildcard in its `original` sigma pattern to compile on either two-reader tier. The retained theorem itself compiled unchanged. [Diagnostic](WireObserve.lean) · [Tag qualifier and theorem](../shared-realization/tag-wire.patch) · [Older retained client](../../retained-reads/Cases.lean) · [Retained theorem](../../retained-reads/Retained.lean)

**Publication.** The historical tag-only file driver wrote the correct split output and then returned failure because its post-write check compared the complete name arrays. The final driver verifies both original-to-edited role equations before publication. Running on an existing write-only destination (mode 0200, user ID 1000) still replaced the sentinel and returned status 1 on post-write readback with `permission denied`. The output's SHA-256 was `07d35bc53acaadda15c8a5da5eef8f4311d380deb714744d5ff2c0547dd78f44`. Contractual edit refusal and a filesystem error after publication have different observable effects. [File-level check](../shared-realization/ApplyFile.lean) · [Original and updated driver outcomes](../shared-realization/publication.json)

For replay with the frozen structural source and interface directories, set `upper` and `lower` to the matching proof and product directories, `sdk` to the 4.29.1 binary directory, `review` to this directory, and `fixtures` to a temporary directory generated with the linked DSO generator. Independently build the two additional clients in an empty temporary directory. The SDK directory must be on `PATH` as well as supplying the `leanchecker` executable, since that program invokes `lean` itself. Published recovery builds both source families. [Source recovery](../shared-realization/replay.py)

```sh
export PATH="$sdk:$PATH" LEAN_PATH="$PWD:$upper:$lower"
cp "$review/Identity.lean" "$review/WireObserve.lean" .
for m in Identity WireObserve; do
  lean -DwarningAsError=true -o "$m.olean" "$m.lean" && leanchecker "$m" || exit 1
done
lean --run WireObserve.lean "$fixtures/control" '$ORIGIN'
lean --run WireObserve.lean "$fixtures/split" '$ORIGIN'
```
