# Typed program-row construction: verified bounded comparison

The isolated typed writer has source-qualified **raw construction success** on the existing `PlacementConditions`. The independently checked 204-module world also includes a direct emitted-header/PHT/DYNAMIC-address theorem, conditional on header and selected-column write compatibility. It does not establish useful-source success of the complete checked public operation or transfer the complete protection contract. The selected 185-module release at `01239437b63ac5d4aa91f0362f76a7183b7ce388`, its writer and reproduction archive are unchanged. No architecture selection or production retirement follows.

[Independent verification](evidence/final204/mask-independent-verification.json) checks the actual source-reverse closure, all owned declarations, warning-free default-200k/std3 audits, legal joint imports and all 12,622 original transitive bindings. Runtime code remains the primary frozen pair `22a89e…` / `171e62…`. The live schedule bridge is `dcd8…`; the final elected-address consumer is `3bc39…`. Earlier `fd025`/198 and `071454`/202 compilations remain historical evidence.

## What the theorems establish

* [construct_success](sources/ConstructorPrefixBridge/ConstructorPrefixBridge.lean) composes existing independent source conditions with the actual typed writer and proves raw `.ok` construction.
* [program_prefix](sources/TypedProgramReadback/TypedProgramReadback.lean) reads the actual typed PHT prefix through the existing program-table reader.
* [construct_selected_address](sources/TypedSelectedAddress/TypedSelectedAddress.lean) joins the actual construction schedule, derives `runtimeHeader` from header-byte agreement and reads the actual final PHT to select the requested unique DYNAMIC address. It requires `HeaderMask` and selected suffix-column compatibility, admitting equal-value overlaps.
* Conditional whole-byte equality still needs the concrete typed/scalar row-action equation. The bounded attempt to derive it was stopped after the [default-budget failure](evidence/stopped-comparison/attempt12.log). Generic compiled helpers are optional research, not that missing theorem.

The strengthened public theorem exposes successful source computations for preparation, the terminated component, typed row action, PHT, scalar suffix, DYNAMIC rows and pool bytes. [SourceWriteMask](sources/SourceWriteMask/SourceWriteMask.lean) proves executable finite checks equivalent to the two pure masks. The [source-only replay](evidence/final204/source-only-report.json) passes on the ordinary source, late stack alias and equal DYNAMIC-address overlap with RUNPATH `xxxxxxxx`: no target argument, target reader, emitted file or output oracle is involved. These are finite executions, not a general theorem that useful ELF/source families satisfy the masks. The probe does not check all `PlacementConditions`.

**Public limitation:** the unchanged runtime has no named exported schedule function. The proof exposes deterministic successful source equations, and the probe reconstructs them; acceptance of their mask predicates over an independently useful source family remains open. The separate named-schedule `e49` ablation makes the emission relation definitional but is not selected and has no migrated useful-success theorem. This comparison does not turn historical scalar rows into requested meaning.

The final pure typed PHT need not survive later reference writes. A source admitted by the old complete protection premises aliases GOT0 with GNU_STACK.p_paddr. Scalar and typed writers emit identical accepted bytes, yet that field changes from 130528 to the new DYNAMIC address 130080. This [counterexample](evidence/adversarial/handoff.json) refutes **final whole-row equality**, not transient PHT-prefix equality followed by a common suffix. Reconstructing a broad scalar/per-field proof stack is a failed abbreviation control, not a new semantic requirement.

## Compile and replay

Use Lean 4.36.0-rc2 commit `b35cb10cf2ced51a2fd1880cfdbf75c71ab7a35a` and mathlib `25af27fb7047bced697eba2c9c7932584be12c21`. Extract the unchanged insertion `reproduction.tar.gz`; its own `build.py` constructs the empty-project parent:

```bash
cd /path/to/extracted-parent-bundle
python3 build.py --lake /path/to/pinned/lake --mathlib /path/to/mathlib4 --jobs 3 --replay
```

From this comparison directory, give that exact parent and successful build explicitly:

```bash
python3 build.py --parent-bundle /path/to/extracted-parent-bundle \
  --parent-build /path/to/verified-parent-build --evidence sources \
  --lake /path/to/pinned/lake --mathlib /path/to/mathlib4 --diagnostics
```

The portable wrapper checks source/artifact pins, constructs a fresh frozen additive bundle and compiles its actual source-reverse closure. Fourteen primary modules and five separately classified diagnostics are in [sources.json](sources.json). Root independently executed this repo-copy wrapper with `--diagnostics`: all nineteen packaged modules compiled fresh against the verified 185-module parent, and the [complete 204-module build and joint audits passed](evidence/package-checks/root-final-build-result.json). The [original transitive audit](evidence/final204/mask-independent-verification.json) is separately sealed. No project binaries are shipped.

Use the resulting experiment build for actual public replay:

```bash
python3 evidence/independent-runtime/replay-typed-checked.py \
  --parent-bundle /path/to/extracted-parent-bundle --build /path/to/experiment-build \
  --typed-driver sources/TypedRunInsertion/TypedRunInsertion.lean \
  --lake /path/to/pinned/lake --mathlib /path/to/mathlib4
```

All [21 checked CLI cases](evidence/independent-runtime/checked-report.json) passed. The [paired runner](evidence/paired/replay-paired.py) additionally takes `--parent-bundle`, `--build`, `--drivers sources`, `--late-alias evidence/paired/fixtures/late-alias.elf`, `--mem-alias evidence/paired/fixtures/mem-alias.elf`, `--own-input evidence/paired/fixtures/untouched-fields.elf`, `--lake` and `--mathlib`. It executes both raw constructors and both literal public entrypoints; its [three-case report](evidence/paired/report.json) includes a deliberately wrong expected digest that is actually rejected.

[replay-domains.py](replay-domains.py) takes the same parent/build/alias/SDK arguments plus `--evidence sources`, and distinguishes the old memory-alias source refusal from the admitted stack alias. Its [portable run passed](evidence/final202/portable-domain-report.json). The paired and domain reports use literal RUNPATH `xxxxxxxx` on the aliases. Ordinary CLI/shrink controls use `/example`. All four original adversarial Compare runs use `xxxxxxxx`, explicitly supplied in the [request companion](evidence/adversarial/request-companion.json).

The independent [clean-extraction smoke](evidence/clean-smoke/report.json) checks the parent archive and 189 available artifacts, executes eight CLI controls (six accepted, two exact refusals), then six upstream controls on freshly emitted typed files. Its [entrypoint](evidence/clean-smoke/verify-clean.py) takes `PARENT_ARCHIVE EVIDENCE_DIR TYPED_DRIVER VERIFIED_BUILD SDK_ROOT MATHLIB ORACLE NEW_OUTPUT_DIR`; `EVIDENCE_DIR` is this directory's `evidence`. It consumes an explicitly supplied verified build rather than compiling one. The first wrong-request attempt is [preserved](evidence/clean-smoke/r1-incident.json); its corrected run does not erase the F9 recurrence.

Finite ELF replay covers little endian. The schema/row theorem is byte-order-parametric, but no big-endian ELF fixture or native-loader execution is claimed.

## Costs and replacement controls

The [corrected final cost](evidence/cost/final-mask204-cost.json) distinguishes:

| Source scope | Physical | Nonblank |
| --- | ---: | ---: |
| New primary: 14 files, including actual reader/proof/CLI callers and masks | 865 | 814 |
| New scalar diagnostic driver | 20 | 19 |
| New source-only mask probe | 45 | 45 |
| Retained external protection sources: 3 files | 283 | 271 |

The actual direct-consumer import cone is 147 modules / 16,926 physical / 15,349 nonblank source lines; the raw-success cone is 140 / 16,387 / 14,844. These are different scopes from optional structural experiments and the complete 204-module catalogue. Earlier 272-, 474- and 513-line snapshots remain dated evidence, not final whole-comparison counts. One report incorrectly classified the retained PresealProbe as new; the corrected Git-attributed report supersedes it.

Two owner-verified replacement ablations are kept separately: [unified](ablations/unified/) grows runtime source by 42 physical / 39 nonblank lines; [named suffix](ablations/named-suffix/) by 43 / 39. Unchanged checked/CLI callers compiled, but the [old constructor proof fails](ablations/unified/old-proof-attempt.log). Neither has a full reverse proof migration or general guard/applicability equivalence theorem. Live proof retirement is **zero**. Replacement replays are owner-only, separate from independent reproduction of the primary runtime.

The [stopped research inventory](evidence/cost/research-cost-stopped.json) charges compiled generic helpers and failed drafts separately. The 37-line held row draft and 74-line failed field draft are not live verified endpoints. Future tactic improvement does not reverse the decision to stop the scalar comparison campaign.

## Library and retained-reference controls

The [library report](evidence/library/library-results.json) checks actual last-writer semantics against core reverse lookup, saving two lines in that observer and preserving equal/differing shared-byte controls. A separate schema-column proof saves eleven lines with direct byte-order cases. These are bounded alternatives; no whole-endpoint concision claim follows. First-match lookup is explicitly refuted. The final primary uses the verified reverse-lookup observer.

The [selected-mask diagnostic](evidence/selected-masks/sealed-report.json) includes an equal GOT/DYNAMIC-address overlap accepted by both public CLIs. Its three positives compare computed-prefix bytes with emitted bytes. It does **not** evaluate the actual source-only suffix-last-write predicate. The two changed emitted outputs are target-byte ablations, not admitted-source counterexamples or a useful-source theorem.

The [shrink controls](evidence/shrink/scope.md) distinguish restoring ordered path meaning, descriptor compaction and upstream directory-based shrink. Upstream replacement preserves a live NEEDED suffix but erases the same old path under its unshared-reference classification. The [post-NULL pair](evidence/shrink/dead-tail.json) has identical active DYNAMIC rows and strings but different scrub decisions, because upstream enumerates physical dynamic rows past DT_NULL. This is a distinct scanner/reference-enumeration observation, independently replayed by root. It proves neither global obsolescence nor Nix/native-loader equivalence.

```bash
python3 evidence/shrink/replay.py ORACLE \
  evidence/shrink/0-original-runpath-output.elf \
  evidence/shrink/1-original-roundtrip-output.elf FRESH_DIRECTORY
python3 evidence/shrink/dead-tail.py ORACLE \
  evidence/shrink/0-original-runpath-output.elf ANOTHER_FRESH_DIRECTORY
```

Those scripts pin the upstream executable, source/output hashes and the `/example`-absent environment. They consume included checked Lean bytes and invoke upstream; they do not rebuild the Lean insertion. Original private-stage command records remain provenance, not portable entrypoints. [Selected-parent pins](selected-parent-pins.json), [package status](package-status.json) and the package manifest delimit this comparison. Broad ELF/ABI/loader adequacy, full checked useful-source insertion, protection transfer, parity and architecture/concision remain open.

## Source-only mask replay and decision

```bash
python3 replay-source-masks.py --parent-bundle /path/to/extracted-parent-bundle \
  --build /path/to/experiment-build --probe sources/SourceSuffixMain/SourceSuffixMain.lean \
  --stack-alias evidence/paired/fixtures/late-alias.elf \
  --equal-alias evidence/selected-masks/source-got-dynamic-address.elf \
  --lake /path/to/pinned/lake --mathlib /path/to/mathlib4
```

The first independent mask harness guessed ten PHT demands; the actual source has seven. The [failed harness and correction](evidence/final204/source-mask-harness-incident.json) are preserved. No runtime, source condition or compiler limit changed for the corrected replay.

Retain the selected original baseline and retire no code or proof API. Test a named deterministic schedule with the installed consumer, then prove mask acceptance from a useful ELF/source family or integrate the masks as justified source restrictions. Complete Boundary, GNU/version, protection, retained context and whole public useful success remain deciding obligations. Broad parity and architecture/concision remain open. The named-schedule emission factoring is a separate bounded experiment, not a silently selected runtime.

The [named-schedule ablation](ablations/named-schedule/STATUS.md) exports the actual schedule and defines emission from it. Its runtime grows by eleven physical/eight nonblank lines and its separate emission-equality proof has thirteen/twelve. The two raw controls agree with the original runtime. The `rfl` sharing statement and successful-schedule emission equation are not readback or alternate useful-success theorems. This owner-only ablation remains unselected; no speed benchmark or retirement is claimed.

The two large historical transitive-binding records are stored losslessly as deterministic gzip files; [original and compressed hashes plus extraction commands](evidence/historical-audit-compression.json) preserve their byte-exact provenance.
