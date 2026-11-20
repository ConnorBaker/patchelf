# Ordered compound action comparison

This rejected comparison uses actual production `0dd2f5e4d5f06ba429ee18e688f6c75e61127023` and its coherent existing artifacts. It adds no production dependency or writer. `Action.lean` imports the actual Flags caller; `expected` calls existing `PathOccurrences.goal` on the real SET-stage source, then maps simultaneous provider substitutions and prepends the actual `addedDynamicStrings` request prefix. Version effects reuse `PathVersionNeeds.providers` exactly.

Decision: retain the existing small production checks (10 physical lines for `providers` plus `checkAfter`, plus one Flags call). A new generic action layer has no demonstrated source reduction. The reusable result is `actual_added_action`: the ordered common action agrees with the actual ADD meaning, including incoming request normalization and retained source duplicates. `step_composition` gives its semidirect composition law. The generic version map is a charged research-only adapter, not another adopted interpreter.

The laws prove identity and composition for the actual row operation. They do not identify concatenated substitution requests with sequential substitution: a->b,b->c maps original a to b when requested simultaneously, but two successive operations map a to c. Repeated keys use the final request. Changing two providers to the same spelling preserves two resulting occurrences.

Seven previously emitted normal matrix outputs were independently re-read with actual path and version readers (`cases2.log`). The source's actual SONAME operation is identity on every original role; adding that identity request leaves the expected action unchanged. This is not a new native run with a SONAME flag. Source-only DYNAMIC tag mutants exercise eight multi-path/force/length combinations; a real p0m0 source exercises absent->present (`multi2.log`). These are actual reader/goal tests, not native adequacy claims. `controls.log` checks ADD ordering, request-only sorting/deduplication and retained duplicates. `laws2.log` contains strict kernel proofs of identity and three concrete substitution discriminators.

A nonidentity SONAME setter can alter physical sharing before SET. Therefore the goal must be acquired at its actual phase; applying this operation blindly to original bytes is not justified. Similarly, foreign `--print-needed` observes the stage after path change and before additional NEEDED entries. Its output remains an effect even when a later operation fails. The final-file action alone cannot replace that phase-local print.

Costs: Action 68 physical lines; identity/discriminators 15; actual controls 76; total 159. Zero production lines retired, no new normal/native build, no fresh whole dependency closure, no stronger source-useful success theorem. Existing coherent product artifacts were reused; new research declarations compile under SDK 4.29.1 with only standard axioms. Failed proof attempts remain as original logs; the initial Array `decide` examples did not reduce and were replaced by separately labeled executable controls, not claimed as kernel proofs.

Actual ADD source-useful composition remains open: a future intermediate qualifier success cannot be used as original-source applicability. A useful join needs original resources deriving SET success, then deriving the actual ADD qualifier and both phase observations. This comparison supplies the denotational bridge but does not assume that missing implication.

## Portable replay

Provide the pinned SDK executable and a coherent already-built product tree from commit `0dd2f5e4d5f06ba429ee18e688f6c75e61127023`. The script verifies source hashes for the actual caller and consumed definitions, creates a new output directory, compiles the two proof modules and runs the three control modules. It does not build production or certify the supplied artifact ancestry.

```sh
python3 replay.py --lean /path/to/lean --product-source /path/to/repo/lean \
  --lean-path /path/to/repo/lean/.lake/build/lib/lean:/path/to/Cli/.lake/build/lib/lean \
  --output /new/empty-parent/replay-output
```

`fixtures.tar.gz` contains the exact retained source and emitted ELF inputs; hashes are in `manifest.json`. The two multi-path inputs change only each actual source SONAME tag to RPATH or RUNPATH, preserving its value and all other bytes. The nine-goal tests verify both linked and every acquired runtime role. Original failed and successful proof logs are preserved separately in `original-logs.tar.gz`. The repaired portable replay receipt is `replay-receipt.json`. No new native executions are attributed to this packet.
