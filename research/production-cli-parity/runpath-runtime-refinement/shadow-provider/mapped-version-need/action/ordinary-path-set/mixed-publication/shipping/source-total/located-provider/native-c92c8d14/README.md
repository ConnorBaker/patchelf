# Combined native concision check: c92c8d14

Exact candidate `c92c8d1436b2352795c68f6a4abe5803fe658df2` was built **once**, with the normal default Lake target, pinned Lean 4.29.1 Linux AArch64 and Cli `7802da01beb530bf051ab657443f9cd9bc3e1a29`. All 308 jobs completed. Native SHA256 **c08a20f024939600f0176b6515faeb9d8196accbcf79f8bd39c83c9d47082d5c**, 161,137,208 bytes. Selected eff95 was restored from the SHA-verified archive `5c13160f…`; no second native build or integration-ref update occurred.

Compared with eff95, **144 of 145 actual native link inputs are byte-identical**. Only MixedPathSpelling's object changes. **154 of 155 recorded imported IR facets are identical**; only MixedPathSpelling.ir changes. GrowEOF's IR and linked object remain exact after removal of its 93 physical alias lines. The historical receipt does not bind the two unimported Main/Patchelf root IR files, so it is not evidence about those two IR hashes; their actual linked inputs are covered. Five imported facets change: GrowEOF public/server OLean and MixedPathSpelling public/server OLean/IR. All other 461 imported facets match, including the sole recorded private facet. Of 157 module root OLeans, only those two change.

All **157 typed compiler import maps are unchanged**: 3,101 transitive module assignments, 9,304 imported-facet occurrences, 466 distinct facets. A separate actual `lean --deps` invocation on every source binds **420 direct selected-module edges**. The compiler setup source hashes are recorded; their absolute-path-dependent JSON hashes are not represented as unchanged. Sources/configuration match their exact Git blobs, including the two production changes and documentation. Counts include project and reached Cli sources, with the pinned SDK external.

| Closure | Modules | Physical | Nonblank | Physical delta vs eff95 |
|---|---:|---:|---:|---:|
| Main | 144 | 33,409 | 29,935 | −77 |
| Library | 64 | 22,252 | 19,851 | −93 |
| Union | 157 | 38,227 | 34,335 | −77 |

The Main and union nonblank delta is −81. This is a source reduction with one changed executable object; the new native is 2,440 bytes smaller. It is not a runtime-throughput measurement or a claim that removed aliases remain available to arbitrary external proof clients. The complete normal product/library build compiles its actual consumers.

The unchanged original suites pass **65/0/9 upstream**, **80/0/1 local**, and **25/0/6 properties** (pass/fail/skip; properties seed 20261119, 31 attempts). All twelve fixture/tool/script/result comparisons against eff95 pass. These 155 named suite verdicts are the historical baseline; any newly added semantic test is recorded separately.

Actual command checking includes the six-original historical matrix (36 native commands plus fifteen companion groups), 40 candidate commands on ten located-provider originals in both orders, and all 56 candidate/eff95 commands on the retention alias and seven high-bit/duplicate-slot controls. Every eff95 success remains a byte-identical complete file. Both editors have 26 successes and two refusals in the latter matrix; only the watched opaque-read source refuses, preserving original bytes and destination sentinel/mode/mtime. The distinguishing version alias remains output `71dc3d9f…`, preserving `00 00 02 00` at both freshly elected runtime-role VERSYM reads. The old four fragile failures remain admitted by the same alternative safe placements, with their original version words retained.

The located matrix **reuses 120 frozen reference records**, rather than rerunning unchanged selected-eff95/cached4f/upstream command inputs. It checks actual executable hashes and every original hash, uses the same fixed request/order schedule, and marks those records `executed_here=false`. Its 40 c92 normal commands are actually executed. Existing VM output digests remain reference observations, not a new VM proof campaign. The smaller matrices also execute the selected editor afresh, so the comparison includes actual paired commands beyond the separate pure equivalence evidence.

There are 36 historical moved-package guest calls and **108 new actual guest calls** on distinguishing/equal/disjoint originals and both selected/candidate outputs, in initial and moved directories, lazy/eager and with both/new-only/old-only provider alternatives. Original returns 35, edited returns 88, and missing required provider returns 127. No guest claim is made for the modified hidden/high-bit controls or the earlier dynbusy unresolved ordinal.

`replay.sh REPO EMPTY_STAGE SDK CLI` reproduces one normal build, bindings, precise direct dependency census, suites and commands using the frozen earlier helpers/fixtures. It requires the verified prior archives and cached toolkit, and excludes concurrent use of the two historical exact fixture paths. Syntax and source recovery/checkers are verified without performing a second build. `comparison.json`, `typed-deps.json.gz` and compressed per-command receipts carry the exact scopes above. The verified native archive is retained under `~/.cache/patchelf-research/verified-native/<SHA256>/patchelf.zst`; independent decompression matches its native hash.

Temporary stages are held for the requested checked-in semantic regression and independent review, then retired in a separate cleanup receipt. The historical suite report is kept unchanged.
