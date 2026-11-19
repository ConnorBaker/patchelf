# Exact CString value projection: Nix timing trial

This private research successor optimizes the actual `RoleCore.readText` value projection while keeping its logical definition, public callers, bounds and errors unchanged. The compiler consumes a kernel-proved `@[csimp]` equality. Three selected Lean sources are local; all other selected sources come from the verified [public-useful package](../useful-public-insertion/). No production code is replaced.

The actual original hotspot is `SymbolObservation.readCells` inside `SelectedHash.capture`. Input I/O/Buffer construction and source decoding finish quickly; original full capture exceeds a separate 75-second staged budget on both immutable Nix inputs. `cstringAt` constructs the entire suffix and documentary support although the caller consumes only `.value`. The optimization validates the whole original span, then scans through the first NUL using a Std iterator, avoiding irrelevant trace construction in this projection. Complete result/error equality is proved; full GrowRead support semantics remain available and unchanged.

| Actual matched measurement | Nix executable | libnixutil |
| --- | ---: | ---: |
| First256 symbol cells, original |8757 ms|1830 ms|
| First256 symbol cells, equivalent fused value|36 ms|14 ms|
| All symbol cells, fused diagnostic|224 ms (2713)|229 ms (2542)|
| Full unchanged UsefulWitnessMain, optimized imports|7.827 s|10.665 s|
| Literal first full-caller refusal|RW selection|RW selection|

The first256 paired fingerprints agree, and universal Lean equality covers the complete result. The full original run did not finish, so there is no empirical paired full digest comparison. These are single sequential interpreter measurements on the same shared AArch64 host, not native-throughput or statistical estimates. Peak process RSS remains around1.3GB; no memory reduction is established. Exact source-level potential suffix volumes are226032146 versus195046 bytes through firstNUL for Nix, and175257298 versus154272 for libnixutil. These are not measured hardware memory accesses.

Both full callers now stop at their requirement for EXACTLY ONE flags6 LOAD: each source has two. No Nix output is constructed, and later placement/useful/profile stages are unreached. The separately invoked staged `qualifiedSites` probe bypasses the early LOAD election and later reports `stale source GOT0`; it is not the literal full caller's first refusal or an ELF-invalidity conclusion. The original two60-second unknown-stage ecological timeout records remain unchanged. Compare exact paths/hashes/commands and stage boundaries in `evidence/`.

All four original ordinary RUNPATH/RPATH × Some-empty/nonempty controls pass the literal source-only UsefulInsertion qualifier and actual checked public realization, matching all four original target hashes. No native ELF is executed. No guard is weakened. Profile expansion, loader/Nix equivalence, architecture selection and production migration remain open.

The selected cone280 is235 source-reverse fresh plus45 whole-transitive-source-identical reuse,8851 owned declarations, warning-free/default200k/std3 and joint checks. The24995-binding consistency audit explicitly distinguishes retained original captured contexts from fresh contexts reconstructed through a frozen one-write isolated topological build and monotone artifact observations. It does not claim original before-compile raw capture for fresh modules. Immediate artifact equality was not a reuse criterion.

Selected optimizer source costs are+78physical/+68nonblank, including helper proofs. Diagnostic probes, newly authored portable support and reused source-reverse support are separately counted by `package-source-cost.json`; there is no retirement or concision credit. Authentic original/fused probe sources and nine error/bounds controls are retained for inspection. Detailed private provenance locations in historical receipts are evidence references, not executable package dependencies.

## Reproduce

Use the pinned Lean4.36.0-rc2 b35cb10 toolchain and mathlib25af27f, and first obtain a source-consistent public313 bundle/build via the parent package. The build verifies the exact original313 manifest hash and creates the identical selected280 source manifest before starting source-reverse compilation. It accepts arbitrary local paths:

```sh
python3 build.py --parent-bundle "$PUBLIC313_BUNDLE" --parent-build "$PUBLIC313_BUILD" --out "$NEW_FROZEN_BUNDLE" --lake "$PINNED_LAKE" --mathlib "$MATHLIB"
```

The existing source-reverse runner prints its fresh build directory. Use that directory as `--build`. For source assembly/hash verification without compilation, add `--prepare-only` (actually exercised; reproduced the exact frozen manifest).

```sh
python3 replay.py --bundle "$NEW_FROZEN_BUNDLE" --build "$FOCUSED_BUILD" --lake "$PINNED_LAKE" --mathlib "$MATHLIB" --positive-input "$ORDINARY_A471_ELF" --nix-executable "$NIX_099B6B11" --nix-util "$LIBNIXUTIL_B936D524" --out "$NEW_REPORT_DIR"
```

This single portable procedure checks source/artifact hashes, runs the literal unchanged full qualifier on both exact Nix binaries with60-second process-group timeout cleanup, checks the recorded RW-selection refusals/no outputs, and reuses the parent's byte-exact four-positive replay. It neither copies nor executes native Nix programs. Input paths may differ; hashes must match. Only relevant allowlisted environment variables reach child processes; no environment values are published. Portable runner smoke results are sealed in `evidence/portable-replay.json`: both refusals rechecked (18.397/13.014 seconds on the shared host), and all four positives again matched. These repeated wall times show host variability; they do not establish a fixed speedup.

The raw timing probes are inspection/diagnostic sources outside the selected280 cone. Original probes require the unchanged parent313 imports; fused SymbolReadBench additionally uses its diagnostic CStringFusedReader against that original parent (do not mix its duplicate diagnostic constants into the selected optimized reader world). Their frozen commands and results are evidence, not extra compiler substitutions. Reconstructing probes uses the same pinned compiler and existing per-module audit machinery; the portable replay exercises the actual selected final caller instead.
