# Runtime-only trailing-path removal

`remove-path INPUT OUTPUT` is the default executable for this scoped research operation. It reads the actual ELF64 runtime header, program table, DYNAMIC table and referenced strings, requires exactly one RPATH/RUNPATH at the final live DYNAMIC position, and turns that row into the terminator. It preserves the residual word, file size and every byte outside the eight-byte tag. It writes the output only after construction succeeds.

This replaces the high `DirectBoundary` source route for this observation. It is not a production patchelf replacement. It retains the string pool and obsolete path bytes; it does not establish Nix cleanup, sections, hashes, debugger referents or complete loader equivalence.

The useful theorem `RuntimeTrailingRemoval.remove_useful` takes successful **source** runtime-header/program/DYNAMIC decoding and finite source-only `Resources`. It proves actual computation success and actual target runtime decoding of the ordered nonpath rows and enriched entries, with the same pool. `meaning_useful` derives the existing `DirectSpecification.pathMeaning none`, without a target-check premise. Resource conditions require the trailing path, nonpath/nonzero preceding rows, capacity and file bounds, and separation of the overwritten tag from the ELF header, PHT and pool. These are source validity/resources and an explicit conservative supported profile, not universal ELF validity. No named section table is required.

`RuntimeRemovalMain` is a test harness that compares interpreted runtime payloads. It is not the default executable. `RuntimeRemovalSourceMain` evaluates the actual source `Resources` through its constructive Decidable instance.

## Reproduce

Use the manifest's pinned Lean 4.36.0-rc2 and mathlib revisions. Build with:

```sh
tar -xzf reproduction.tar.gz
python3 runtime-removal/build.py --lake /path/to/lake --mathlib /path/to/mathlib4
export LEAN_SDK_LAKE=/path/to/lake
export MATHLIB_ROOT=/path/to/mathlib4
./remove-path input.elf output.elf
```

An independently established consistent parent may be supplied with `--parent-result RESULT.json --parent-olean OLEAN_DIRECTORY`. Reuse requires every selected transitive source ancestor to be identical; immediate artifact equality is not used to skip a source-reverse dependent. Without a parent the script builds the complete frozen primary closure. Compilation and all-owned axiom checks use default recursion and 200000 heartbeats, reject warnings, and permit only standard axioms. The owner reused an established consistent313 parent and compiled the additive leaves; this is not an owner cold build. Independent audit is separate evidence.

## Costs and comparison

`cost.json` counts exact selected project source files, including erased proofs. The low CLI and abstract useful-proof cones exclude `DirectBoundary`. The optional high comparison is charged separately and is not imported by the default CLI or proof. `RuntimeOldAgreement.remove_eq_old` proves identical actual Buffer output on the old admitted domain, and `runtime_eq_old` proves the source observation is definitionally the same. The high historical route receives no live retirement credit merely for existing as comparison evidence.

The finite report records two ordinary working AArch64 ELF sources and sectionless copies: useful source resources accept all four; runtime rows, pool and every enriched entry match the deletion meaning; all four source and output programs exit zero. Both sectionless copies are rejected by the high source reader. Optional measured call timings are finite interpreter observations, not an asymptotic benchmark or complete ABI claim. Failure controls require a source without a trailing path to reject without overwriting an existing output or creating a missing one.

The frozen complete source closure and build scripts are in `reproduction.tar.gz` (extracts `runtime-removal/`). The readable `sources/` directory contains the new primary leaves; `comparison/RuntimeOldAgreement.lean` is optional high proof. `primary-manifest.json`, `optional-high-comparison-manifest.json`, `cost.json` and `evidence/` pin the exact cuts. The package does not edit or replace production. The incremental reproducer was run with seven fresh additive leaves over 42 source-transitively unchanged parent modules; it is not a cold-build claim. Original failed attempts and superseded development runs remain in the owner stage identified by the evidence records.

## Independent receipt and optional GOT law

The primary frozen source cut is independently checked by commit `a4f0d0b`, with its receipt copied to `evidence/independent-primary-receipt.json`. That review compiles sixteen additive leaves (the seven low-removal leaves plus nine direct-activation leaves) on its established332 parent, checks all owned declarations and original bindings, joint imports and seventeen finite controls. It includes independently made sectionless sources and a real Some-empty → low-removal round trip. This is incremental verification, not a cold-build or complete loader claim.

`comparison/RuntimeGOTOldDomain.lean` is a separate optional corollary: it calls the existing `StrippedRemoval.remove_runtime_useful` and substitutes actual Buffer equality. Its source observation is definitionally the same runtime decoder. It preserves the existing None path meaning and actual RuntimeGOT observation only under the **old** Boundary admission and old optional-GOT resources. It introduces no new reader and supplies no target/check premise. It gives no GOT guarantee to the expanded sectionless family. The owner-compiled corollary is23physical lines; its complete optional high cone is129modules/15643physical/14179nonblank, recorded in `comparison/runtime-got-cost.json`. Neither that cone nor RuntimeOldAgreement is imported by the default low CLI or its useful proof. Independent comparison verification is sealed in commit `dac0d80`, with receipt `comparison/evidence/independent-receipt.json`: two fresh leaves, thirteen owned standard-axiom audits,697 original bindings with zero mismatches, and a joint import PASS. There is no new finite/native replay or cold-build claim. This optional source is additional to the primary reproduction archive and consumes the existing committed `runtime-got` high comparison package; it is not part of the default executable.
