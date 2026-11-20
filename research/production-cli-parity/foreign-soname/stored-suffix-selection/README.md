# Stored suffix selection for foreign SONAME

Candidate `f39b5b1b60495779bab654e309ec1092a117eea7`, based on `cce725c4`, accepts a request for `ibz.so.1` inside the existing string `libz.so.1`. On real ARMhf and s390x libz with its string-pool LOAD made writable, the public command now succeeds. The frozen baseline refuses that edit. A genuinely absent name still elicits the same refusal in both binaries. The baseline and candidate are separate production trees. [Exact source patch](selector.patch.gz) · [all 36 editor outcomes](evidence/editor.log)

## Source and proof

The candidate changes one production module. It preserves the first whole entry returned by `StringTable.findOffsetOf`. If that read misses and the tag is SONAME, it visits the terminators in file order. For an entry long enough, its terminating byte and the requested length identify one possible suffix start. The candidate accepts that index only when the actual `StringTable.lookup` returns the requested bytes. Linked and runtime roles may use different indices. This search is separate from allocation for a missing string and from the typed host route.

The selector law proves whole-entry preference for every tag, and first-NUL lookup soundness for every successful result from either branch, on arbitrary pools and requests. The proof derives the old branch by induction over the actual recursive scanner. A third theorem applies the existing `StoredNeeded.Site.matchesWindows_eq` to obtain the actual window acceptance used for path indexing. `PathIndex.choose` first tests the old field value and then enumerates all candidates compatible with every site sharing a field. That priority differs from whole-entry preference. A literal test puts an earlier suffix at index 1 and a later whole entry at 5. Additional cases cover a missing terminator, a one-pool suffix, and a non-SONAME tag. [Selector laws](proof/StoredIndex.lean) · [executable cases](proof/PreferenceCases.lean)

The public theorem is the preceding stored-source law rebound to this candidate. The changed source plan computes each role’s target using the production selector. The remaining 21 research modules retain their source hashes. Source qualification establishes success of the real setter and its command publication on the original profile, with the two roles, non-SONAME references, relocation and separately elected VERDEF observations read back on its returned bytes. Eight additional source witnesses exercise both suffix lengths in both foreign classes and both permission settings. Each preserves the 28 VERDEF auxiliary names independently read from the section and runtime roles. Source qualification for fresh allocation, universal suffix-search completeness, general shared-index coordination, and full parity are outside this result. [Rebound plan](proof/StoredSonamePlan.lean) · [complete public theorem and applicability](../stored-source-law/README.md) · [eight additional source outcomes](evidence/suffix-qualified.log)

## Controls

| Original library | Old pool file offset | Baseline suffix pool | Candidate suffix pool | Indices for `ibz.so.1`, `1` | Base Verdaux index |
|---|---:|---:|---:|---:|---:|
| ARMhf | 3316 | 67816 | 3316 | 1312, 1319 | 1311 |
| s390x | 4416 | 119268 | 4416 | 1254, 1261 | 1253 |

The writable controls change only PF_W in the owning LOAD. The refused operations leave an existing destination sentinel and the source unchanged. With an unchanged read-only source, the fresh spelling `libz-0123456789abcdef.so.1` still allocates in both binaries. Each successful foreign case and the four original/writable source controls were linked by GNU ld and executed by glibc under QEMU on the target architecture. Across 20 worlds the linked client requests the exact SONAME, the requested no-load handle identifies the opened object, and a discriminating versioned lookup returns 14 for the good version and 92 for the wrong version. The wrong no-load handle yields 23. The native AArch64 route produces the same files for both binaries on all twelve attempts. Each links under the requested name, returns zlib version 1.3, and returns 169 from the selected versioned function. [Foreign inputs, outputs and tools](evidence/guest-suffix.json) · [host comparisons](evidence/native-suffix.json) · [raw and interpreted metadata](evidence/suffix-probe.log)

On both foreign libraries and the native control, fresh allocation puts the active base-version spelling at a new file coordinate. Mutating its old position on the output changes a raw watch while preserving the linked, runtime and common version definitions. Mutating the new position produces `Xibz.so.1` in the elected definition. This intervention applies to fresh allocation. Original raw coordinates and active name retention are different observations. [Actual readers and interventions](controls/FalsifyCoordinates.lean) · [ARMhf](evidence/arm-intervention.log) · [s390x](evidence/s390x-intervention.log) · [AArch64](evidence/native-intervention.log)

## Source and artifact cost

The command theorem’s compiler-selected closure contains 20 research modules (1,476 physical lines), 86 production modules (25,354), and two Cli modules (1,778). The whole union with identity and the literal driver contains 22 research modules (1,516). The pure endpoint consumes 13 research modules (1,087) and 11 production modules (3,370). The selector increases the production command closure by 19 physical / 17 nonblank lines. The separate selector law and test are additional research files and excluded from those endpoint counts. [Cost by endpoint](evidence/costs.json) · [110 source/artifact and dependency records](evidence/bindings.json.gz)

A second clean proof replay compiled all 22 research modules, audited 703 declarations, and reproduced all ten previous invocations. Both inventories agree byte-for-byte on all 110 module records. [Replay results](evidence/public-replay.log) · [receipt](evidence/replay.json)

The incremental production build rebuilt ClassSoname, Flags and Main, the complete reverse set from the changed module. All 95 other project modules have the same setup, trace and recorded output facets as the independently reviewed cce freeze. We verified 674 output facets, 5,160 actual imported facet occurrences and all 88 public production/Cli objects. The pinned executable SHA-256 is `e6a95c5e53d7ac2d6e7cd61bbf87c28d073f2b6939b3d6180b8ec97abaede9e0`. The reviewed baseline SHA-256 is `6bac92f88244089447f354a1f4961ef95422b62010c07eb073695879becfa685`. This uses the sealed cce incremental ancestry and SDK. No cold-rebuild or complete upstream-suite result is claimed. [Candidate records](evidence/verified-build.json.gz) · [candidate build](evidence/build-suffix.log) · [cce provenance at research commit 15a462d9](../cce-independent-provenance/README.md)

## Replay

Use the pinned Lean 4.29.1 SDK, built f39 and cce trees, Python 3, readelf, the original ARMhf/s390x Debian zlib inputs from the ordinary controls, and the matching native AArch64 library (SHA-256 `52a1d5c0cbffb3596c7f0636cb1af8e131e00eb77ff92d1353057d5161d420d3`). The foreign guest bundle has static QEMU in `usr/bin`, glibc in `{armhf,s390x}/usr/lib/TRIPLE`, cross GNU as/ld in `tools-TRIPLE/usr/bin` and their host shared libraries in `tools-TRIPLE/usr/lib/aarch64-linux-gnu`. The original occurrence-136 source archive is tracked in this research checkout. Pass new output directories. Historical argv entries in the JSON identify the original run. The replay matches results, source and emitted hashes independently of those paths. [Fixture package hashes](../ordinary/README.md)

From this directory, with paths set in the shell, run

```sh
python3 proof/replay.py --production "$f39" --sdk "$sdk" --arm "$arm" --s390x "$s390x" --archive "$archive136" --out "$public"
python3 controls/SuffixControls.py --baseline "$cce/lean/.lake/build/bin/patchelf" --candidate "$f39/lean/.lake/build/bin/patchelf" --arm "$arm" --s390x "$s390x" --native "$native" --work "$worlds"
python3 controls/GuestSuffix.py --tools-and-sysroots "$guests" --foreign-soname-fixtures .. --work "$worlds"
python3 controls/check.py --sdk "$sdk" --production "$f39" --public "$public" --work "$worlds"
python3 ../stored-source-law/inventory.py "$public" "$f39" "$sdk" "$new_inventory"
```

To audit the recorded incremental build in its frozen source environment, run the following with the baseline records from research commit `15a462d9`. Compiler setup and trace files record absolute paths to actual build inputs, which must still exist for this provenance check.

```sh
python3 proof/verify_build.py --production "$f39" --parent-records "$cce_records" --log evidence/build-suffix.log --inventory "$new_inventory" --report "$new_report"
```
