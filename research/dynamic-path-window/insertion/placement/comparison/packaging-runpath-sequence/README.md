# Automatic RUNPATH insertion and fresh standalone removal

`PackagingRunpath.run` is the normal byte-rooted caller. It first tries stored text or the fixed vacant tail with the complete enrolled profile, then tries original-source DYNAMIC/pool rehoming with the complete profile. It calls the actual standalone remover on the emitted middle file. A failed candidate never authorizes a weaker metadata-blind fallback.

`PackagingRunpath.useful` proves actual computation success from the independent original-source union `PackageVersionRunpath.Ready` or `PackageVersions.PkgRehomeReady` with mandatory `EagerPlaced.policy`. Each result carries requested RUNPATH and retained nonpath/declared-symbol observations, actual re-elected optional relocation geometry/rows and ABI value-equation name queries, paired GNU Need/Def/provider meanings, and eager masked VERSYM observations at source, middle and final files. Source numeric resources and finite source-reader checks determine admission; no future target qualification is an applicability premise.

This is pathless-source insertion, not replacement of a pre-existing path. Stored means an existing string-pool spelling. ABI name inputs are not evaluated relocation values, symbol bindings, provider resolution or general loader safety. The supported query/eager profiles and original rehome resources remain restrictions. The two CLI filesystem writes are not atomic; distinct output path strings do not prove filesystem alias freedom.

## Sources and verification

The immutable fixed-origin catalogue has 420 project sources, 34,859 physical / 32,037 nonblank lines including erased proofs and historical comparison clients. The actual normal CLI and rereader union reaches 412 sources. `cost-and-scope.json` gives all hashes, dependencies and individual cones. Twenty local source overlays supplement exact prior package mappings. The source resolver includes elaboration dependencies recorded in the selected graph. Source size is not executable size and no production retirement or whole-goal concision is claimed.

The owner compiled 13 added leaves against the source-consistent 407 parent and checked 4,581 actual fresh transitive bindings. Independent source-reverse review is recorded separately when complete; the owner receipt does not claim a fresh 420-module build. All eleven finite replay cases pass: seven accepted cases reread every enrolled observation, four refuse before publication. They include stored/fresh/no-spare rehome, a relocation-referenced symbol outside the declared DYNSYM prefix, a huge ignored counted RELATIVE ordinal, damaging JUMP_SLOT and unknown-kind refusals, and the live GNU version-name alias.

The fixed-tail writer refuses the live GLIBC alias for new text while stored `libc.so.6` succeeds. A separately tested safe interior position exists; this is a limitation of this fixed-origin family, not an impossibility result. The parametric interior successor is not selected here.

`evidence/differing-plt-refusal.json` is separate from those eleven controls. On the genuine runtime-vs-SHT differing-PLT fixture, the caller refuses: the fresh span overlaps live GNU Need support; relocation/name and eager guards pass. Rehome separately refuses `stale source GOT0`. The fixture also lacks a second DYNAMIC slot, so interior string choice alone cannot fix it. No native target execution is claimed after this refusal.

## Reconstruction and replay

Use the pinned Lean 4.36.0-rc2 AArch64 SDK and matching mathlib described by the parent `package-version-sequence` package. From a checkout containing these packages:

```sh
python3 build.py --repo REPO --out BUILD --lake LAKE --mathlib MATHLIB
python3 replay.py --lake LAKE --mathlib MATHLIB --imports BUILD/imports \
  --sources BUILD/source --input INPUT --sha256 INPUT_SHA256 \
  --text '$ORIGIN/lib' --out NEW_DIRECTORY
```

`--prepare-only` verifies/reconstructs sources without compilation. Exact whole-transitive-consistent artifacts may optionally be reused with `--parent-imports`; each reused node requires its exact artifact hash and recursively reusable parents. Without reuse the chosen source closure is rebuilt. Supply `--root MODULE` to reconstruct a different recorded root. Replay copies its input, verifies immutable source hashes before/after, uses distinct output files and cleans up timed-out process groups. `--expect refuse` checks that neither output was published. Historical receipt commands contain original private paths as provenance; reconstruction and the portable replay require no such paths.
