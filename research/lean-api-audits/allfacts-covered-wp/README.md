# Actual allFacts adapter comparison

Decision: reject the Std.Do substitution. This is an additive, compiled comparison of the same executable `VersionSupport.allFacts`, `coveredRows`, and `fromPools`; no product or existing proof source is modified.

| Architecture | New/replaced proof sources | Existing caller project cone |
| --- | ---: | ---: |
| Exact CoverSuccess baseline | 53 physical lines | 62 modules / 18,980 lines |
| Short direct generic success + adapters | 51 (19+32) | 63 / 18,978 |
| Std.Do bridge + adapters + required generic success | 66 (19+11+36) | 64 / 18,993 |

The direct alternative saves only two lines after charging the extracted generic lemma and adapter modules. The WP alternative adds 13 lines over baseline. It still requires the custom recursive allFacts success lemma, and the second actual adapter still splits its Except result. `mvcgen` handles the monadic composition but supplies no induction rule for this custom dependent recursion. No runtime reduction, production retirement, source-domain expansion, or meaningful concision improvement is claimed. Keep the current baseline.

Both alternatives retain exactly the original `Covered`, source bounds, licenses, row-shape, and source read assumptions. The WP bridge proves ordinary Except success equivalent to `wp` with True success and False exception postconditions. This is a proof convenience for the source qualifier, not a writer-WP applicability condition. No modeled/emitted target validator is added.

Controls use the same actual allFacts: `[0,2,3]` returns the first error, `[3,2]` returns the other earlier error, and empty/duplicate-success lists succeed. The four laws close by `rfl`; the operation has not been replaced. All six comparison leaves compile. The generic direct law uses propext/Quot.sound; actual covered/fromPools direct and WP adapters use standard propext/Classical.choice/Quot.sound. See controls.log and wp.log. The latter retains SDK warnings that mvcgen is experimental. Earlier failed guesses of Except.isOk_map/isOk_bind and an initial incomplete mvcgen continuation are recorded in incident-notes.md.

Exact SDK: Lean 4.29.1 aarch64, commit f72c35b3f637c8c6571d353742168ab66cc22c00. Existing library sources are `Std/Do/WP/Basic.lean` (`Except.instWP`, `Except.of_wp_eq`), `Std/Do/WP/Monad.lean` (`WPMonad.wp_bind`) and `Std/Do/WP/SimpLemmas.lean` (`WP.pure`, `WP.bind`). Original source links:

- https://github.com/leanprover/lean4/blob/f72c35b3f637c8c6571d353742168ab66cc22c00/src/Std/Do/WP/Basic.lean
- https://github.com/leanprover/lean4/blob/f72c35b3f637c8c6571d353742168ab66cc22c00/src/Std/Do/WP/Monad.lean
- https://github.com/leanprover/lean4/blob/f72c35b3f637c8c6571d353742168ab66cc22c00/src/Std/Do/WP/SimpLemmas.lean

The prior project closure already imports the Std.Do SDK closure, so this comparison adds zero SDK source modules. `cost.json` records a source inventory using actual prior project closure metadata plus current covered-role leaves and a comment-aware SDK import traversal; this is not a new full binding audit or a fresh product build. All project modules outside the changed leaves are the identical supplied coherent prefix.

Replay: `python3 replay.py --sdk /path/to/lean-4.29.1 --imports /path/to/coherent/covered-role-imports:/path/to/coherent/product-imports`. The supplied prefix must contain actual `CoveredRoles`, its source closure, and `Certify`; the script builds only the six comparison leaves. Original covered sources are under `research/production-cli-parity/installed-nix-version-needs/cache-bearing-original/source-name-domain/covered`. receipt.json pins these exact source files and local results. No private default imports or product build are embedded in the replay.
