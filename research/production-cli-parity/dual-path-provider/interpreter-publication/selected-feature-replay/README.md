# Dependency feature replay on 027b

This comparison uses the archived normal executable for 027bebb8545be85dd5e7c0b4a9b3732ae0ca28e6, SHA-256 `24c5d45c323c4708c37ae4f0d29211352d25c00e5406c436d95a7b0a8ee3e768`. The comparisons use the selected 229ce624/ceeccc32 executable `4bfddbe6…` and the intermediate 298e41ad/912e9c71 executable `31a06eab…`. The replay authenticates all three complete executable digests.

| Ordinary native control | Result |
| --- | --- |
| 16 selected grouped REMOVE, ADD and REPLACE invocations on the two compiled i386 clients | All three editors produced the selected complete file for every request. Independently decoding each emitted file at both PT_DYNAMIC and the executable's original instruction-selected address returned the requested dependency sequence. |
| Case 70, 30 ADD commands including repeated calls | All three editors agreed on all outcomes and file hashes. |
| Case 71, ten commands on the full and stripped client | Four setup ADDs, four standalone REMOVEs and two standalone REPLACEs agreed on all three editors. The case checks both readers at each stage. |
| Case 72, 12 commands | 027b reproduced every 298e output and diagnostic. Two suffix cases and the shared-index case each gained two successful publications over 229, covering fresh and pre-existing destinations. The incompatible index refused on all three editors with the same diagnostic and retained the destination state. Successful edits passed the original compiled-address, linked and mapped readings and preserved the enrolled object's bytes. |
| Ordinary direct ADD on five original source families | The 027b editor reproduced all 25 selected output hashes, diagnostics, return statuses and destination permissions. Cases include two new names in either order, duplicate request operands, sparse layout and duplicate original references. |
| Raw `@file` ADD operands | On all three executables the literal bytes FF 6E produced the source-certified files for singleton, pair and reissue. |

The full suite, property tests and interpreter discriminator are independently recorded in the [native publication receipt](../README.md). These targeted runs reopen emitted files under the fixture observers. The earlier guest executions and loader results retain their separate evidence. [All command hashes and diagnostics](commands.json.gz) · [25 direct ADD commands](add-direct.json.gz)

## Proof transfer

The ordinary ADD, fixed-span reissue, balanced REMOVE+ADD, direct REMOVE and two-pool REPLACE terminals all transitively import the changed Flags, Parser and Validate modules. The original registered span, retained-object conditions and source qualifications therefore need a terminal check on 027b. Several useful lower computations and results do have identical product source cones, including OrderedAdd, DirectRemoval, BaseRead, ScheduleEq, SuffixRead and TaggedLaws. The historical module-level trace records each difference. [Traced product sources](source-trace.json)

We then re-elaborated the original theorem sources against 027b and checked their kernels. The hypotheses, requested meanings and reached ordinary publication statements are unchanged. These separate unions include the normal Main root and share many modules.

| Rebound public source contract | Modules | Physical lines | Direct imports |
| --- | ---: | ---: | ---: |
| Ordinary ADD, batch and reissue on registered original resources | 171 | 35,753 | 381 |
| ADD with the original fixed reader span carried across calls | 172 | 35,829 | 382 |
| Direct standalone REMOVE and balanced REMOVE n + ADD n | 180 | 36,291 | 398 |
| Original-source two-pool REPLACE with common indices, suffix lookup and retained object | 215 | 38,485 | 459 |

* **REMOVE** takes the original compiled-reader context. The standalone original qualifier produced the seven earlier complete files, including unequal original reader lists, a shortened view and a duplicate. The two guard negatives still decline. Balanced publication requires the specific original multiplicity and ordered transposition. Its five earlier complete files and both refusals survive. The remaining grouped combinations in the 16-command matrix have finite evidence here. [REMOVE and balanced bindings](remove-bindings.json.gz)
* **REPLACE** takes each original reader's admissible indices for the shared field and the registered retained reads. Five suffix/common-index cases gave exactly the certified ordinary files. Three other original cases matched their prior files. A source with disjoint possible indices gives the source error `no common dependency index`; the ordinary fallback gives `version-table observers require allocating writer` and retains the sentinel. The two suffix hashes and the shared-index hash also match the native case 72 outputs in this replay. [REPLACE bindings](replace-bindings.json.gz)
* **ADD** covers the original source qualifications for singleton, batch and repeat calls, the destination write/chmod equations, and the independently supplied fixed-span variant. The 25 unchanged ordinary research leaves and the separate fixed variant were checked through the real command. [ADD bindings](add-bindings.json.gz)

The complete historical ADD runtime replay also passed on 027b, including the 25 first publications, 24 subsequent ordinary files, nine qualified series checks, source refusal controls and the fixed-span and counted-byte chains. All three replay processes exited zero. Root independently checked seven kernels and verified every source, public interface and direct import in the 215-module REPLACE graph. [Completed replay logs](completed.json.gz)

These feature results support promotion on the stated dependency contracts. Other inputs and changes to the interpreter's declared section geometry policy are covered separately. Exact normal source and facet identities are recorded in the [027b lower ledger](normal.json.gz).

## Reproduction

From the research Git root, set `D` to this directory and `CACHE` to the SHA-addressed verified-native directory. Each executable occupies a temporary pathname and is removed after its controls.

```sh
python3 "$D/replay.py" "$CACHE" /tmp/commands.json.gz
PYTHONDONTWRITEBYTECODE=1 python3 "$D/direct_add.py" "$CACHE" /tmp/add-direct.json.gz
python3 "$D/source_trace.py" /tmp/source-trace.json
```

The successful replacement replay builds its lower and proof clients in one module tree. An initial secondary audit path split a shared Patchelf namespace between directories and failed to find MappedVersym. A single joined directory resolves it. The secondary audit initially supplied the library compilation of PathRoleRequest. Mixing its private facets with the research public facet failed. Rebuilding that one module under the research compile options reproduced all four historical digests. Both kernels then passed with all 215 public-facet hashes matching the actual first replay.

The Lean replay takes the previously bound 027b product prefix, including sources, a copy of the supplied 159-module ledger and the Lean 4.29.1 SDK bin directory. It recompiles research clients, verifies their original source hashes and direct import names, records the new actual import facets, and runs the same original-source controls and kernels. The three invocations are independent. Historical output labels in unchanged drivers contain predecessor revision names. The lower manifest authenticates the actual 027b sources and compiled artifacts used here.

```sh
for family in remove replace add
do
  python3 "$D/rebind.py" "$family" "$LOWER" "$D/normal.json.gz" "$SDK" "/tmp/$family-bindings.json.gz"
done
```
