# Native diagnostic: compound strings and interior retention

Runtime `286e0e4b104e1d907f48a2eb19d58149e486ec98`, test-only child `95085f2e20ab1f38b99edcb28f2423081831e099`, compared to selected `3e473afcfd361dc43eea17ae489b2db0a63924bc`. One cold normal `lake build patchelf` completed 298 jobs on pinned Lean4.29.1/Cli7802da0. Rejected24cb was never built. No baseline AOT build was made.

Native SHA `fea04896d279a0faaa431858bf277fd90b9fa7d1ee500c9ed41d34d88c946386` (161,792,232 bytes). `main.json.gz` binds all146 source modules,436 distinct compiler-input artifact paths,2,834 transitive compiler bindings,343 direct imports and148 linked objects, including generatedC/setup/link inputs. Root independently rehashed the complete graph and executable. Main is34,548 physical/30,959 nonblank, +143/−78=+65 production lines against selected3e; no new product module. All tracked Lean sources are162 files/37,460 physical/33,603 nonblank (+65/+62). Measured against selected3e, four modules change source, facets and generatedC;86 modules have changed complete compiler bindings despite only four emitted artifact records changing. All146 were freshly compiled, so unchanged output bytes are not substituted for ancestry verification. The permanent compressed archive was independently decompressed/rehashed (`archive-check.json`).

**Not selected; parity failed.** The original frozen26-control driver stops on stock libzstd: selected emits7cb3… at1,103,584 bytes;286 emits8200… at1,131,376 bytes. `native-controls.log` preserves that failure. A separate record-only continuation completes all26 and records precisely that hash/size difference; the other25 commands, including EFBIG, directory/open and late chmod failure, match frozen status/diagnostic/source/mode/event facts. Both changed stock outputs validate and report the requested path; both remove the original `$ORIGIN/` NUL-string occurrences. Those facts do not settle all retained observations.

The independent suite at `a461bc28b7cc3f27ed5167a2e3717a9a252a202d` reports local59 failure: a mapped NOTE payload is zeroed. Two installed output layouts change (libzstd and Nix glibc loader); package execution checks are distinct from byte retention. The repaired700-byte interior controls pass, as do10 API/earliest-error controls,20 warning controls, and root's29 mixed cases (25 successes/four refusals). See `suite/` for full statuses, errors and readbacks. No failure is waived by construction/proof success.

Replay the diagnostic without building, using the two hash-bound native archives and the unmodified pinned installed source:

```sh
python3 replay.py --native /abs/candidate --selected /abs/selected-3e --installed /abs/libzstd.so.1.5.7 --report /abs/comparison.json
```

A fresh self-clean replay completed all26 on2026-11-22T04:19Z. This checks the known mismatch explicitly; its completion is a reproducibility result, not a parity claim. `run-controls.py` and its failed original log remain unchanged. Shared fixture generators and GNU seed are referenced from their existing checked-in sources rather than duplicated. `bindings.py` records original compiler inputs from the single complete consistent cold tree; historical scratch paths in the ledger identify those captured inputs, not a promise of permanent live paths.

The sole warm builder `/tmp/patchelf-interior-native-z7hm_fgf` remains explicitly held by root for a possible frozen source successor. All verification borrowers have released. No cleanup allocation is claimed yet, no worktree/ref was promoted, and no second build is authorized by this receipt.

Final custody disposition: root explicitly authorized reuse of the sole warm builder for the frozen75e successor, then released it after verification. The shared builder and marker are now removed. Sibling `../product-75e2eee56/cleanup.json` records560,844,800 bytes reclaimed once; no separate286 reclamation is counted. The immutable286 failures and verified permanent native archive are preserved.
