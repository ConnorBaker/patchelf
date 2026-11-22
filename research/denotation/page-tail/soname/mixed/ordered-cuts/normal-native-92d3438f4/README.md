# Normal native comparison: source-enrolled row cuts

Frozen runtime `92d3438f49baacc790ba956b413263961a70aa20`, tests-only child `7a53c74723f3b0125bf7fb044e95654a0b43e1d4`, compared to selected `75042a33be65cd29a1a80974422e50c2a2e49f8a` (75e executable). This is the direct enrolled-cut comparator, distinct from2f/a5. One fresh source-consistent normal `lake build patchelf` completed298 jobs with pinned Lean4.29.1/Cli7802da0. Previous AOT donors were retired; the baseline was recovered and rehashed from its verified native archive, with no baseline build.

Native SHA `9d860196efbcd414150386a64208036e785db3cc9db26f16c30c239bc9de7981`,161,807,344 bytes. `main.json.gz` (SHA7287c130ca8e8ab5e591395faa98242dffb566893d881432fec750123dfb0982) records146 actual Git/Cli source modules,584 output facets,146 setups/generatedC records,343 direct imports,2,834 complete transitive compiler bindings,436 distinct input artifacts and148 AOT/link objects plus link trace. Original compiler-bound paths are rehashed against a single consistent cold closure. Root independently checked every source/facet/setup/generatedC,import binding,input/object and the real executable. `source.json` pins archive,version and every non-Lean build input inspected before first invocation; no full environment capture was made.

Main is34,613 physical/31,021 nonblank. The production diff against selected is+62/−19=+43 lines acrossFlags/PathRows; no new normal module. All tracked Lean sources are162 files/37,525 physical/33,665 nonblank (+43/+41). Comparison-selected75e records two changed source/facet/generatedC modules,unchanged direct imports and two changed complete binding maps; this is a measured output comparison, not a reuse argument. All146 were freshly compiled.

Actual normal matrix `mixed29.json` has29 successes, with native validate, independent linked/mapped ordered-row readers and real exec/dlopen results. finish_semantics independently compared all29 normalized complete output observations to the candidateVM and found exact agreement. Compared with selected,20 of25 incumbent successful outputs are byte-identical;five baseRUNPATH layouts have different file hashes while other recorded observations agree. Four previously refused mixed commands gain success. This is an explicit representation change, not25-byte-parity. Source/cut feasibility proofs and universal scope remain separate research claims.

Shared26 normal publication/error controls exactly match selected outputs/status/stdout/diagnostics/source immutability/destination modes and late open/chmod behavior. API10 earliest-error/trailer cases and warning20 also match. The separate suite8d7a927933ab0c6156aab863af806bb65ae0c3e0 owns `suite/`: normal74+91,properties,42 installed (41successes/same refusal),supplemental17 including actual counted `@file` bytes `new\0hidden`,foreign/cache/retainedNOTE/holes/options and actualOS40 package contexts. See its exact per-case records,including five incumbent hash changes and strict refusals. Tests are finite evidence; no universal native/ELF correctness claim follows.

Reproduce the26 public/event controls without rebuilding:

```sh
python3 replay.py --native /abs/candidate --selected /abs/selected-75e --installed /abs/libzstd.so.1.5.7 --report /abs/result.json
```

Reproduce the actual29 matrix from its existing source and single checked-in fixture package:

```sh
python3 ../../replay.py --editor /abs/candidate --validator /abs/candidate
```

A fresh self-clean26 replay passed before teardown. The shared26 runner verifies hashes and reuses existing checked-in fixture generators/seed; its temporary outputs are self-cleaning. The29 runner independently reopens every success. `archive-check.json` records independent decompression/rehash of the sole permanent compressed candidate native. Historical absolute build paths in the ledger identify captured inputs and do not promise a live scratch tier.

All native,proof,suite,finish and root read loans are released. No integration ref was mutated and no promotion authority is claimed. The sole builder `/tmp/patchelf-direct-scan-native-z1kt65in` and exact ownership marker are removed. Bounded pre/post scans of registered project temp roots,three project workspaces and relevant cache resolved996 symlinks through intermediate hops and found zero incoming references,pointers or active users. Unrelated Nix builds were excluded;453/453 inaccessible process-FD directories are disclosed. Cleanup recovered **549,502,976 last-link allocated bytes** across3,082 regular inodes;zero shared allocation is claimed. Verified SDK/Cli,user inputs,permanent native archives and tracked historical evidence remain untouched. No private product branch/worktree was created or promoted. See `cleanup{,-pre,-post}.json`.
