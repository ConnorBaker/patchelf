# Named schedule and elected ELF readback

This research successor to [5030030's comparison](../typed-program-rows/README.md) gives the typed writer one executable named schedule and installs its actual elected-field reader. The original selected writer and insertion archive are unchanged. The independently compiled primary catalogue has 201 modules: 17 source-reverse dependents rebuilt and 184 reused only with identical entire transitive source. The [final independent seal](evidence/primary-verification.json) checks all 12,123 original transitive bindings with zero mismatches. [21 actual checked CLI cases](evidence/checked21.json), [five source/public cases](evidence/source-public5.json) and [three paired raw/public cases with a deliberately wrong digest oracle](evidence/paired3.json) pass.

## Result and limits

[NamedScheduleSuccess](sources/NamedScheduleSuccess/NamedScheduleSuccess.lean) derives actual scheduling and raw construction success from the existing `PlacementConditions`. It reuses the established inversion for common preparation and guards. It does not require scalar/typed byte equality or reconstruct a first-17 scalar proof.

[NamedSelectedAddress](sources/NamedSelectedAddress/NamedSelectedAddress.lean) consumes that same schedule. Existing source conditions plus successful source-mask acceptance imply actual construction, the original header through `runtimeHeader`, actual `readPrograms`, and the unique elected DYNAMIC address. `sourceAccepts` evaluates the actual schedule, including its guards; it does not inspect a future output. Its header and selected-column predicates permit equal-value overlaps. This DYNAMIC address is a realization observation, not the user's requested path meaning. General source-family acceptance of the masks, full target `readDynamic`/Boundary, requested RPATH meaning, protection and checked-public useful success do not follow from this theorem.

The [shared checked workflow](sources/CheckedGapInsertion/CheckedGapInsertion.lean) is the existing complete certifier used by the normal public CLI. [Six arbitrary-input definitional controls](sources/CheckedWrapperEquations/CheckedWrapperEquations.lean) preserve the scalar and typed step/realize/round-trip wrapper workflow for the given actual insertion callback, including failures. They do not prove universal equality to the 5030030 writer bytes or errors; finite replay supplies matched old/new fixture evidence. This workflow is distinct from an optional raw endpoint that checks only elected masks. The selected observer scans only its elected byte columns; the bounded source reduction is not a runtime speed benchmark.

## Actual controls

[cases.json](cases.json) pins five inputs, literal request RUNPATH `xxxxxxxx`, exact diagnostics and output hashes. Three positive source checks include ordinary insertion, a later GOT write into GNU_STACK.p_paddr, and an equal GOT/DYNAMIC-address overlap. The occupied source fails on resources. The header-alias source has header=false, columns=true and accepts=false, yet the normal checked public operation succeeds: `e_entry` and DYNAMIC VA both change from 130528 to 130080. Public certification therefore does not imply the stronger whole-header-retention contract. The mask-checked endpoint refuses that source without emitting a file. No native loader claim follows.

The source checker runs the complete schedule guard pipeline; the old comparison's source-only diagnostic reconstructed a subset. Their domains are not assumed equal. Source acceptance and realization are separately exercised, so a driver that calls both may compute the schedule twice.

## Reproduction

Use the pinned SDK and mathlib from the [unchanged parent](../../../reproduction.tar.gz). Build that extracted 185-module parent with its own `build.py` first. Keep this directory beside the committed `typed-program-rows` directory: [sources.json](sources.json) uses eight byte-exact relative references to avoid duplicating old sources. Nine changed/new sources are local; [source-index.json](source-index.json) records each origin.

```bash
python3 build.py --parent-bundle /path/to/extracted-parent \
  --parent-build /path/to/verified-parent-build --evidence . \
  --lake /path/to/pinned/lake --mathlib /path/to/mathlib4 --diagnostics
```

The two build scripts are unchanged from the previous verified package. The [actual repo-copy wrapper smoke](evidence/portable-build-smoke.json) and [all seventeen source/dependency paths](evidence/package-path-audit.json) were independently checked. Root also independently ran this exact repo-copy command with `--diagnostics`: [all 201 modules and joint audits passed](evidence/root-repo-build201.json), with 22 affected fresh and 179 whole-transitive-source-identical parent modules. The generated frozen bundle and successful build are printed by the builder. Replay both the source-only checker and the literal normal checked CLI:

```bash
python3 replay-named.py --bundle /path/to/generated-bundle \
  --build /path/to/successful-experiment-build --fixtures fixtures --cases cases.json \
  --lake /path/to/pinned/lake --mathlib /path/to/mathlib4
```

The script checks source/artifact/input/request pins, exact refusal text, accepted bytes and the header-alias entry change. Compile evidence and replay records are indexed below; private original paths inside raw records are provenance, not required command arguments. Finite ELF tests are little endian; no big-endian ELF/native-loader replay is claimed.

## Matched source costs and verdict

[Generated whole costs](evidence/combined-whole-cost.json) charge runtime, erased proofs, callers and the 115-physical/102-nonblank equation-control module. Against the previous comparable catalogue excluding three retained external diagnostic files, the old selected catalogue is 20,047/18,314 lines; the new selected catalogue excluding the new equation-control module is 19,819/18,082. Both include runtime, proofs and existing drivers. Including the new equation controls gives 19,934/18,184. The matched source-checker cone decreases by 392 physical/386 nonblank lines and the actual conditional reader cone by 317/318. The typed normal CLI decreases by 15/20; the scalar CLI grows by 10/7. These are different scopes, not quantities to sum.

The shared checked+typed runtime pair decreases from 237 to 222 physical lines. The named predecessor runtime and its small schedule-emission proof were already tracked as an optional 5030030 ablation; entering the selected comparison is not new authorship. [Independent support costs](evidence/final-independent-support-ledger.json) count 71 physical lines of verifier replay/audit support, 54 owner-control lines and 132 reused builder lines separately. The [final matched-cost audit](evidence/combined-final-audit-seal.json) binds the verified catalogue and source ledger. No speedup is claimed from source counts.

The old `ConstructorPrefixBridge`, `PrefixMaterialization`, `FirstSeventeenSupport`, `TypedSelectedAddress` and `SourceSuffixMain` leave this named catalogue. They remain immutable archived comparison evidence; this is not repository deletion or production retirement. The old `GapInsertionSuccess` source proof remains consumed. Do not restart the stopped scalar-row equality campaign or make historical scalar rows the meaning.

Select the combined named schedule/shared-wrapper/sparse-reader route for this matched research client: its proofs, exact fixture controls, source-consistent build and source costs have cleared the bounded comparison. No runtime speed improvement is asserted. Production selection, full useful checked insertion, general mask-family acceptance, protection/Boundary/context retention, whole ELF/ABI adequacy, parity and whole concision remain open. Optional supplied-coordinate payload meaning and contextual-reader work are separate results and are not silently part of this primary candidate.
