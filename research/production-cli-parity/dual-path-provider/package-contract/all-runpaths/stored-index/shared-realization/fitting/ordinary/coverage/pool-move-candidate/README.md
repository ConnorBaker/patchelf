# Ordinary FORCE pool fallback: selected 779d9fe0b

The actual normal command now reuses `MappedPathSet.moveRawPool` when the final ordinary path constructor refuses an admitted nonempty FORCE request. Selected source is **779d9fe0b**, permanently included by integration documentation child **6f71a1903**. The initial native **0739ebec9** is a preserved counterexample: it could publish a stale resolution-cache note. It is not the selected result.

## Actual route and scope

`Patchelf/CLI/Flags.lean:1451` runs `ordinaryPathOutput` through stdlib `toBaseIO`. An existing success takes the existing publisher. Only a construction failure can try the pure fallback; an unusable fallback rethrows that original error. Publication happens once, outside the construction catch, so a write/chmod failure does not retry an editor or publisher.

The fallback enrolls ordinary FORCE, a nonempty NUL-free operand, no foreign/no-clobber mode, valid typed AArch64 ET_EXEC/ET_DYN declarations, the existing supported mapped-path profile, and actual cache absence. It uses the existing writer, moved-only cleanup, elected readback, retained trailer, default validation and `publishPathOrNeeded`. Cache absence is checked by `ResolutionCache.cacheOwner` on both source and result: this includes the section owner and independently selected runtime note. It is not a section-name blacklist. These are supported-profile and resource restrictions, not a claim about all valid ELF.

Moved cleanup licenses both the original and copied obsolete spelling against actual objects, version resources and intersecting live first-NUL string windows. Default cleanup retains its earlier policy. This removes the two designated obsolete strings on the actual zstd source; it does not establish global Nix or loader equivalence, and historical X filling differs from C++ Z filling. `--no-clobber-old-sections` keeps its old refusal. A genuine appended trailer is retained exactly.

## Preserved failure and cache repair

`counterexample-0739/cache-variants.json` records three source-valid synthetic ownership boundaries carrying the exact 100-byte cache record emitted by the real normal cache builder. Each record retains three old `?$ORIGIN/` entries. Section-only, mapped-owned and mapped-renamed-owner sources all cause the old selected command to refuse. The 0739 candidate incorrectly publishes and retains those entries. The three exact sources **and failed predecessor outputs** are archived there as deterministic gzip files; the output hashes are respectively `b74dddc81147cf10daf7e928e224c29591b1cb091c0981ef01478514baa23587`, `d0d2d6a4a9b14afe71f3add67a37985309f4a3835b8dbecd196d67990c804843`, and `e7447c3d73d2571804e98b25abbb659d0a2d6419c68a367ad878a30e06386e68`.

`cache-successor.json` records the selected repair: all three preserve the original diagnostic and destination sentinel. A fourth, genuine cache-builder output already has an old successful route; selected 779 preserves its exact `74ee4a9c…` result. The synthetic ownership boundaries are not deployed cached-library or unwind witnesses. `CacheInspect.lean` uses the actual cache readers; the original reader logs remain beside the counterexample. Root independently reproduced the three refusals and genuine cached success.

## Reproduction without a build

Use the permanent verified-native archives, whose directory names are the decompressed executable SHA256:

- selected: `e09d100b03777b23a00b6370dd4ac800b8bbfdc07adf88f90945799aa7f40cbd`;
- prior selected 027b: `24c5d45c323c4708c37ae4f0d29211352d25c00e5406c436d95a7b0a8ee3e768`;
- failed predecessor: `01a64f02278ec3c2155dee63905855a9492d723ed3c46222b0312e82835fc399`.

They are under `~/.cache/patchelf-research/verified-native/<SHA>/patchelf.zst`. Supply physically separate decompressions to these self-removing runners:

```sh
python3 replay.py SELECTED PRIOR UPSTREAM
python3 cache-replay.py SELECTED PRIOR --counterexample PREDECESSOR
```

The first runner checks 15 literal normal controls, linked/mapped readings, exact prior outputs/refusals, sentinel/mode behavior, obsolete-only spelling, trailer and actual zstd/libz calls. It pins the three original installed input hashes; `--inputs DIR` supports relocated byte-identical copies named `libzstd.so.1.5.7`, `libz.so.1.3.2`, `bash`. The second runner reconstructs all four cache controls from the pinned zstd input and actual prior cache builder; `--source FILE` relocates that input. Both accept `--record FILE`. Upstream executable SHA is `48efde6a0b19fe6d6f371f770f2a67323b5c656fdb0cc93ea1217b3903ab4261`, source `2b4b49d36b62690860414dd127f567be4f1f3208`. No qemu or compilation is required. Both portable runners passed on the selected native.

## Verification and cost

`main.json.gz` binds the exact normal Lake build: **146 modules, 34,252 physical / 30,695 nonblank lines, 343 direct imports, 2,834 compiler-recorded module bindings and 148 native object/library hashes**. Source bytes match selected Git or pinned Cli `7802da01beb530bf051ab657443f9cd9bc3e1a29`; complete compiler ancestry and four interface facets are recorded. `bindings.py STAGE` is the build-record extractor, not an editor. Initial 0739 has its separate immutable journal in `counterexample-0739/main.json.gz` (34,248 physical lines). There was one normal native build and shared incremental successors, not parallel native builds.

Against base fdc9b2620, selected product adds **62 net lines**: Flags +35, moved cleanup +21, the existing Licensed Decidable instance +6. There are no new product modules/imports. `production.patch` is the exact full delta. The +6 changes only proof-decision execution, using actual payload length; `LicenseEquality.lean` kernel-checks all-input writer equality including failures. Its 22 proof-only lines add one module to the already shipped 10-module/3,524-line low closure. This is not a source-usefulness proof for all newly admitted fallback inputs.

The compiled genuine zstd edit completes in about one second; the old unoptimized move exceeded 412 seconds before termination. The ordinary libz and Bash prior successes remain byte-identical. The source-to-command Bash family rebind on 779 reused 251 complete unchanged bindings and freshly compiled all eight affected research clients: both kernels and the actual file result passed, 3,054 research declarations have standard axioms only. Its only source proof repair was `Bool.false_or`; it proves the existing fitting family, not the new fallback family. See sibling `fallback-proof` and `pool-choice` for separately owned proof/feasibility evidence.

The sole full native suite/cohort successor receipt is **61a55440426aa8612c948e9cbac0036af7b29392**, sibling `product-suite/cache-guard-779d`: 160 named outcomes plus 42 installed trials, 41/42 installed successes including the new zstd result, all 40 earlier successes byte-identical. Initial 0739 suite receipt **29eee0ca9ae32d0ecbedb39af9267c043405aff8** remains historical, not cache-safety evidence. Root independently checked normal source/material bindings, package cases and proof transport before selecting 779.

## Status and cleanup

Selected 779 remains an immutable verified stage. The separate parse-sharing comparison **f2c1d1e99** subsequently passed its full all-effects kernel equation, the exact normal native controls, full suites/cohort and actual ordinary source proof; integration **b1fdcd302** contains both tested revisions. Its separate journal is `../fallback-concision/normal-native/`.

After all explicit loans released, the final bounded scan covered 24 known project temp/workspace/cache roots, symbolic targets, process commands and open-file paths. It found no incoming link or live process. The isolated worktree/stage, owned pointer and both temporary product branches were removed; both source commits are permanent integration ancestors. The immediate post-removal scan again found no incoming link. **757,112,832 last-link allocated bytes were reclaimed.** `cleanup-guard.json` and `cleanup.json` record scope and disposition. Permanent archives, borrowed SDK/Cli inputs and user dirty files remain untouched. Unrelated temporary/Nix builds were outside this bounded scan.
