> November 19 protection comparison. The [protection readback](dynamic-path-window/insertion/placement/comparison/protection/ProtectionReadback.lean) derives the actual emitted DYNAMIC/LOAD/RELRO observations from independent source conditions. Compare a typed program-table construction against this scalar writer on the same sources and observations before extending the remaining Boundary, PHT, code, watch and GOT proofs.

> November 19 library and prior-art review. The real mapper counts LOAD occurrences, the raw constructor’s feasibility varies at equal ordered meaning, and the registered RELRO containment guards reduce to two endpoint bounds. A core Nat theorem removes six lines from the selected proof. The two-SDK WP experiment identifies one automation difference. The source-qualified complete permission/retention obligation stays open. [Sources, theorems and decisions](prior-art-and-library-reuse.md).

# Library support for a single constructive ELF definition

Checkpoint note: implementation/status statements below describe the experiments reviewed here. Current accepted constructions, subsequent refutations and remaining obligations are maintained in the [active plan](18-research-plan-and-decision-log.md) and [architecture map](21-architecture-and-implementation-map.md).

The useful library contribution is constructive equivalence algebra, finite identities, and interval reasoning. In the inspected Lean/Std and mathlib sources, I did **not** find an existing dependent, lossless ELF description API that generates reading, writing, loader meaning, and their laws; treating `PartialEquiv` as such an API would be incorrect. Compiled probes develop a shared fixed-width description into a class-dependent, checked header-boundary profile and numeric endian-aware fields, retaining complements and deriving both directions from constructive equivalence composition. These are working partial descriptions, not a complete ELF or loader-semantics API.[^1][^2][^3][^13][^14]

## Scope and source pins

This assessment follows the requested design constraint: the ELF definition is authoritative; there are no independently authored read/write codecs, second ELF reader, or translation backend. The assessment does not assume compatibility with the old Lean representation. The library evidence is mathlib commit `25af27fb7047bced697eba2c9c7932584be12c21` and Lean tag `v4.36.0-rc2`, commit `b35cb10cf2ced51a2fd1880cfdbf75c71ab7a35a`; mathlib's pinned toolchain is exactly that release candidate.[^4]

The negative availability finding is bounded: source filenames and declaration/text searches of this mathlib checkout and Lean's `src/Init`/`src/Std` for codecs, dependent parsers, serialization, bidirectional definitions, optics, and lenses. It is not a claim that no third-party Lean library exists. The relevant APIs actually found and inspected are below.[^1][^2][^3][^5]

## What exists, and what it does not supply

| Existing API | Actual contribution | Boundary for this design |
|---|---|---|
| mathlib `Equiv` | Constructive maps, explicit inverse, inverse laws, composition, product/sum/dependent-family congruences | A user-supplied pair of functions inside `Equiv` is still a hand-authored pair. Use existing structural equivalences to interpret a shared description; do not disguise two codecs as one structure. |
| mathlib `PartialEquiv` | Equivalence restricted to source/target sets; restriction, composition, inverse, equivalence between their subtypes | Does not decide membership, detect malformed input, consume bytes, discover a complement, or construct either map. |
| Std `Internal.Parsec` / `ByteArray.Parser` | Executable parser combinators and a byte-iterator consumer | Parser direction only. No derived writer or generic roundtrip law is part of the inspected parser type. |
| Std HTTP `Header` | Interface exposing `parse` and `serialize` | Two independently supplied operations, with no roundtrip fields. It is not a solution to the single-definition requirement. |

These boundaries follow directly from the structures: `Equiv` contains `toFun`, `invFun`, `left_inv`, and `right_inv`; `PartialEquiv` additionally contains arbitrary `Set` predicates and their mapping laws; `Parsec` is an input-to-result function; `Header` declares separate parse/serialize fields.[^1][^2][^3][^5]

### Partial equivalence is a specification component, not a parser generator

`PartialEquiv α β` supplies total maps whose behavior outside their source/target sets is irrelevant. Its source/target predicates have no `DecidablePred` requirement. `toEquiv` accepts elements already carrying membership proofs, rather than checking raw bytes; `trans` restricts the composed domain but does not create a runtime validator. A proposed executable partial view therefore needs constructive validation, consumption/bounds behavior, error behavior, and an inverse obtained from the shared description. Those are additional design obligations, not services furnished by the name `PartialEquiv`.[^2]

Constructing a `PartialEquiv` from a mere injectivity/bijectivity proposition is particularly unsuitable as an executable inverse: the inspected `Set.BijOn.toPartialEquiv` and `Set.InjOn.toPartialEquiv` are explicitly `noncomputable`. This does **not** mean every `PartialEquiv` is noncomputable; explicitly constructive maps and inverse laws can be executable.[^6]

## Initial fixed-width shared-description experiment

[`new-design-probes/SharedDefinitionEquiv.lean`](new-design-probes/SharedDefinitionEquiv.lean) defines a tiny description language with `opaque width` and `pair left right`. Its generic interpretation produces one equivalence from a finite byte function to the description's derived value type. The pair case is composition of `finSumFinEquiv`, `Equiv.arrowCongr`, `Equiv.sumArrowEquivProdArrow`, and recursive product congruence; no individual schema supplies read/write functions. `read` and `write` are just the forward and inverse projections of this interpretation.[^7][^8]

The same file obtains both roundtrip theorems directly from that equivalence, then describes a one-byte field with a three-byte residual. Editing the field reconstructs through the same inverse while retaining the residual. The derived meaning equation proves that the field has the requested new value and its complement is unchanged. Execution prints `[99, 11, 12, 13]`, and Lean exits successfully under the pinned RC/mathlib combination.[^7]

Reproduction from the mathlib checkout:

```sh
/tmp/patchelf-lean-toolchains/lean-4.36.0-rc2-linux_aarch64/bin/lake env lean \
  /home/connorbaker/Packages/patchelf-lean-rebased/research/new-design-probes/SharedDefinitionEquiv.lean
```

The checked output is [`SharedDefinitionEquiv.log`](new-design-probes/SharedDefinitionEquiv.log). The generic code demonstrates a constructive, shared-definition mechanism, **not** an ELF decoder or loader-semantics theorem: it accepts already bounded, fixed-width byte functions; opaque leaves retain bytes without interpreting them; this initial experiment has no scalar endian conversion, malformed-input check, dependent offset, aliasing, variable-length edit, or loader observation. The following probes add checked class-dependent boundaries and scalar fields; their limits are narrower.[^7]

The file also typechecks `Equiv.sigmaCongrRight`: a family of constructive equivalences for each discriminant yields an equivalence on dependent pairs. This is useful infrastructure for class/endian/version-dependent interpretations. It does not infer that family or identify where its discriminant and payload occur in bytes.[^8]

## Dependent checked header boundaries

[`DependentDescription.lean`](new-design-probes/DependentDescription.lean) imports the original shared interpretation instead of copying its definitions. Its dependent composition first exposes the sixteen ident bytes, then uses `EI_CLASS` to select a 36-byte or 48-byte body, retaining every remaining byte as a dependent complement. The raw wire is a finite byte function of arbitrary length at least sixteen; an executable predicate checks magic, class, encoding, ident version, and sufficient length. `Equiv.subtypeEquivOfSubtype` derives the accepted-input/accepted-value equivalence from that same interpretation and predicate; `read?` adds the constructive decision and `write` is its inverse.[^13]

Twelve checked theorems include accepted header width 52 or 64, both equivalence roundtrips, both laws for the actual `Option`-facing checked interface, complement preservation, and nonvacuity witnesses using a captured native ident. Nine guarded examples accept both classes and both valid encodings, retain trailing bytes, and reject bad magic, invalid class/encoding, and a truncated ELF64 header. Direct execution on `/bin/ls` accepts its ELF64 little-endian ident and reconstructs all 199,464 bytes, including the 199,400-byte complement, exactly.[^13]

**Negative control:** `capturedWire` retains the captured sixteen-byte ident but zeroes the entire body. `capturedAccepted` still proves that this wire satisfies the predicate, although its body-level `e_version` and `e_ehsize` are zero. Accordingly, `Valid` means only the modeled ident/extent fragment; it must not be read as ELF validity. Scalar field interpretation consumes this accepted fragment and does not strengthen its validity predicate.[^13][^14]

The body length genuinely depends on the interpreted ident. Consequently, the complement theorem packages its length and byte function into a dependent pair before asserting equality; it does not pretend that complements with potentially different index types are interchangeable. This probe establishes a partial header-boundary profile: it does not yet check `e_ehsize`, offsets, tables, aliases, or loader observations, and its body is opaque until further interpretations are composed into it.[^13]

## Scalar numeric meaning from the same composition

[`ScalarDescription.lean`](new-design-probes/ScalarDescription.lean) composes the shared byte split with `finProdFinEquiv`: each step combines a byte and the remaining digits into `Fin (256^n)`. The existing equivalence contributes the radix arithmetic, inverse div/mod, and proofs; recursion is on byte count, with no enumeration of all scalar values. A byte-position reversal supplies little-endian order, while big-endian uses the original positions. Core `toFin`/`ofFin` structure isomorphisms specialize the same constructor to `UInt16` and `UInt64`; their inverse laws are existing core theorems.[^14]

Generic theorems prove both scalar roundtrips for every byte count and byte order. Guarded examples show LE `[0x34,0x12]` and BE `[0x12,0x34]` both denote 4660, with the inverse emitting those respective byte sequences. Both 64-bit orders and a 64-bit inverse example also execute successfully. A header-field interpretation composes two scalar16 views into `e_type` and `e_machine`, retaining all other body bytes. It consumes the body from the existing checked dependent view, and selects order from that view's validated `EI_DATA`; it does not inspect the raw file again at independently coded ELF offsets. Applied to `/bin/ls`, it observes `e_type = 3`, `e_machine = 183`, and retains the other 44 header-body bytes.[^14]

The scalar definition supplies a base256 numeric interpretation through the existing finite-product equivalence, and its inverse laws are checked generally. Separate expanded Nat weighted-sum characterizations are **not** proved in this probe; the displayed endian examples are guarded execution checks. The combined probes still lack a generic reference/alias description and a complete field-edit API or loader-semantics theorem. Successful scalar roundtrips do not discharge those obligations.[^14]

## Reproduction, proof dependencies, and measured scope

Run the three modules sequentially with [`new-design-probes/reproduce.sh`](new-design-probes/reproduce.sh):

```sh
research/new-design-probes/reproduce.sh \
  --mathlib /path/to/mathlib4 \
  --toolchain /path/to/lean-4.36.0-rc2
```

The script also accepts `MATHLIB_REPO` and `LEAN_TOOLCHAIN_ROOT`; without a toolchain path it uses `lake` from `PATH`. It creates a disposable olean directory, passes the common source root with `-R`, and adds the temporary directory to `LEAN_PATH` so that dependent and scalar probes import the actual earlier modules. It removes generated artifacts on exit. The checked [`reproduce.log`](new-design-probes/reproduce.log) records a complete successful run; `/bin/ls` is the native Linux example.[^15]

| Probe | Physical source lines, including checks/comments | Theorems | Recorded warm full-source check |
|---|---:|---:|---:|
| Initial fixed-width | 60 | 3 | 1.230 s, including axiom reports |
| Dependent boundaries | 195 | 12 | 1.834 s, including guards/native example |
| Scalar fields | 134 | 5 | 1.178 s, including guards/native example |

These are local warm checks using an existing dependency cache, not clean-build, marginal-import, proof-search, or runtime benchmarks. The axiom reports contain the standard `propext`, `Classical.choice`, and `Quot.sound` dependencies where applicable; the primitive byte-wrapper equivalence has none. There are no new axioms or `sorry`. Executable forward/inverse maps are demonstrated, but this is not a claim that their theorem dependencies are choice-free.[^13][^14][^16]

## Complement and lawful edits: the proposed extension

The composed-equivalence description is one sufficient construction, not an architectural requirement. **Alternative design proposal:** an authoritative dependent byte object carrying provenance, with derived lawful views and constructive update operations, could satisfy the same single-definition constraint without requiring a global inverse or standalone description DSL. The choice must be assessed against the supported ELF profile and edit laws; the library experiments do not establish that one architecture is necessary.[^7][^13][^14]

**Design proposal for the equivalence route:** retain a constructive reversible witness for the complete physical representation, including unmodeled bytes. Semantic projections are observations of that witness. Interpret the one description into both its physical operations and its semantic laws; introduce dependent constructors only when the generic constructor can supply their inverse and validity checks. The fixed-width, dependent-boundary, and scalar experiments support this compositional mechanism. A complete dependent ELF description language, including references and aliases, remains proposed work.[^7][^13][^14]

An independent `Meaning × Residual` product is justified by the probe's fixed disjoint layout. It should not be assumed for the full ELF format. A dependent form such as `Σ m, Residual m` allows the complement to retain layout/provenance information and constraints that depend on the exposed value. In particular, edits that change lengths or overlapping views require a witness that the retained complement remains compatible; a get/put equation alone does not decide that question. The dependent-boundary probe now demonstrates this shape for a class-selected complement, but compatibility under length-changing edits and overlapping views remains a proposed representation obligation, not an existing mathlib residual/lens API.[^7][^8][^13]

**Design proposal:** extend the demonstrated checked header-boundary profile into the intended supported profile, keeping its constructive validity decision and lawful view derived from the same description. Reject unsupported cases explicitly. Its physical roundtrip law must retain accepted bytes exactly, including padding and uninterpreted ranges; its edit theorem must separately relate the changed physical witness to the intended loader observations. Neither an equivalence of byte shapes nor an arbitrary `PartialEquiv` proves the loader claim. Avoid introducing an independent reader to establish that relation: prove it compositionally for the same authoritative description constructors.[^1][^2][^7]

## Where mathlib is worth adopting

1. **Structural equivalences and dependent transport.** The experiment's inverse and both roundtrip proofs come from composition. `sigmaCongrRight` transports dependent payloads with executable inverses. This is a concrete reduction in custom proof infrastructure, and a good reason to use narrow mathlib imports in the semantic foundation.[^7][^8]
2. **Finite entry identities and certified physical order.** `Tuple.sort` returns an executable permutation of `Fin n`; its direction is new position to original identity, and its inverse assigns emitted positions. Existing probes evaluate both directions and prove reference denotation preservation. Its construction uses sorted finite sets and merge sort rather than a choice-based inverse. This can derive reference renumbering from physical ordering, but does not by itself prove GNU/SysV lookup completeness, version behavior, or collision policy.[^9]
3. **Region and alignment algebra.** `Set.Ico`, `Ico_subset_Ico`, `Ico_disjoint_Ico`, and `Disjoint.mono` supply standard set-based framing. `le_smul_ceilDiv` supplies alignment bounds. State the semantics of empty regions correctly: set disjointness includes empty intervals and is not in general equivalent to the simple separated-endpoints disjunction without nonemptiness conditions.[^10]

Use modern core/Std for storage primitives and their theorems. ByteArray already has extraction/append/get-element lemmas, and core `Array.mergeSort_perm` establishes a sorting permutation; neither requires importing mathlib's larger algebraic development. Bitvectors and arithmetic automation likewise do not need a mathlib import merely because the semantic foundation uses equivalences. The representation language can depend on a small set of mathlib modules while its runtime arrays and byte operations remain core types.[^11]

## Dependency and performance limits

Pin both repositories together: mathlib's lakefile sets `fixedToolchain := true`, and the inspected commit requests `v4.36.0-rc2`. Selective imports are an API/build-scope choice, not a promise of tiny transitive dependencies. This audit's reused, partially populated checkout occupied about 745 MB under `.lake/build` and 328 MB under `.lake/packages` after several experiments; these are **not** a clean minimum, marginal import cost, benchmark, or deployment-size estimate.[^4][^12]

Do not select `Tuple.sort` or the function-valued byte representation as a production performance strategy solely from these proofs. Both evaluate constructively, but these experiments establish no asymptotic or end-to-end runtime result. An efficient implementation of an authoritative constructive description may later be justified by an equivalence/refinement law, provided it does not become a separately specified ELF reader or independently maintained translation path.[^7][^9]

## Open Questions

- **[UNVERIFIED]** Which representation—shared descriptions or an authoritative dependent byte object—best expresses the selected ELF profile, deriving validity decisions and lawful edits across extensions and overlapping views? A global equivalence is not assumed necessary. The inspected libraries do not supply the completed ELF API.
- **[UNVERIFIED]** Can a dependent residual preserve arbitrary accepted physical layouts while permitting the intended length-changing edits without imposing unnecessary canonicalization?
- **[UNVERIFIED]** Which loader observations belong directly in each description constructor, and which require a contextual composition law? Representation roundtrips do not settle this.
- **[UNVERIFIED]** What are clean dependency/cache costs, elaboration costs, and runtime costs for the chosen narrow imports and final description interpreter? Current measurements are shared-checkout observations only.

## References

[^1]: mathlib, commit `25af27fb7047bced697eba2c9c7932584be12c21`, [`Mathlib/Logic/Equiv/Defs.lean:64–75`](https://github.com/leanprover-community/mathlib4/blob/25af27fb7047bced697eba2c9c7932584be12c21/Mathlib/Logic/Equiv/Defs.lean#L64), constructive equivalence fields; composition at 160.
[^2]: Same mathlib pin, [`Mathlib/Logic/Equiv/PartialEquiv.lean:107–133`](https://github.com/leanprover-community/mathlib4/blob/25af27fb7047bced697eba2c9c7932584be12c21/Mathlib/Logic/Equiv/PartialEquiv.lean#L107), total maps with source/target sets; subtype equivalence at 277–282; partial composition at 598–604.
[^3]: Lean, tag `v4.36.0-rc2`, [`src/Std/Internal/Parsec/Basic.lean:40–90`](https://github.com/leanprover/lean4/blob/v4.36.0-rc2/src/Std/Internal/Parsec/Basic.lean#L40), input/result parser type; [`ByteArray.lean:32–58`](https://github.com/leanprover/lean4/blob/v4.36.0-rc2/src/Std/Internal/Parsec/ByteArray.lean#L32), byte parser and runner.
[^4]: Same mathlib pin, [`lean-toolchain`](https://github.com/leanprover-community/mathlib4/blob/25af27fb7047bced697eba2c9c7932584be12c21/lean-toolchain) and [`lakefile.lean:57–69`](https://github.com/leanprover-community/mathlib4/blob/25af27fb7047bced697eba2c9c7932584be12c21/lakefile.lean#L57), exact toolchain and fixed-toolchain package setting. Local `git rev-parse v4.36.0-rc2` yielded `b35cb10cf2ced51a2fd1880cfdbf75c71ab7a35a`.
[^5]: Lean, tag `v4.36.0-rc2`, [`src/Std/Http/Data/Headers/Basic.lean:31–44`](https://github.com/leanprover/lean4/blob/v4.36.0-rc2/src/Std/Http/Data/Headers/Basic.lean#L31), separate HTTP header parse/serialize methods.
[^6]: Same mathlib pin, [`Mathlib/Logic/Equiv/PartialEquiv.lean:910–929`](https://github.com/leanprover-community/mathlib4/blob/25af27fb7047bced697eba2c9c7932584be12c21/Mathlib/Logic/Equiv/PartialEquiv.lean#L910), explicitly noncomputable inverses from `BijOn`/`InjOn`.
[^7]: Local reproducible artifact, [`new-design-probes/SharedDefinitionEquiv.lean`](new-design-probes/SharedDefinitionEquiv.lean), checked using Lean `v4.36.0-rc2` and the mathlib pin above; [`SharedDefinitionEquiv.log`](new-design-probes/SharedDefinitionEquiv.log), successful output `[99, 11, 12, 13]`.
[^8]: Same mathlib pin, [`Mathlib/Logic/Equiv/Fin/Basic.lean:224–229`](https://github.com/leanprover-community/mathlib4/blob/25af27fb7047bced697eba2c9c7932584be12c21/Mathlib/Logic/Equiv/Fin/Basic.lean#L224), `finSumFinEquiv`; [`Prod.lean:74–82`](https://github.com/leanprover-community/mathlib4/blob/25af27fb7047bced697eba2c9c7932584be12c21/Mathlib/Logic/Equiv/Prod.lean#L74), product congruence; same file 390, sum-function equivalence; [`Defs.lean:627–634`](https://github.com/leanprover-community/mathlib4/blob/25af27fb7047bced697eba2c9c7932584be12c21/Mathlib/Logic/Equiv/Defs.lean#L627), dependent `sigmaCongrRight`.
[^9]: Same mathlib pin, [`Mathlib/Data/Fin/Tuple/Sort.lean:65–83`](https://github.com/leanprover-community/mathlib4/blob/25af27fb7047bced697eba2c9c7932584be12c21/Mathlib/Data/Fin/Tuple/Sort.lean#L65); [`Mathlib/Data/Finset/Sort.lean:187`](https://github.com/leanprover-community/mathlib4/blob/25af27fb7047bced697eba2c9c7932584be12c21/Mathlib/Data/Finset/Sort.lean#L187); [`Mathlib/Data/Multiset/Sort.lean:33–37`](https://github.com/leanprover-community/mathlib4/blob/25af27fb7047bced697eba2c9c7932584be12c21/Mathlib/Data/Multiset/Sort.lean#L33), quotient lift using merge sort. Checked examples: [`lean-audit-probes/DerivedSymbolOrder.lean`](lean-audit-probes/DerivedSymbolOrder.lean) and its [`output`](lean-audit-probes/derived-symbol-order.txt).
[^10]: Same mathlib pin, `Mathlib/Order/Interval/Set/Basic.lean:280`, `Mathlib/Order/Interval/Set/Disjoint.lean:120` ([interval disjointness](https://github.com/leanprover-community/mathlib4/blob/25af27fb7047bced697eba2c9c7932584be12c21/Mathlib/Order/Interval/Set/Disjoint.lean#L120)), `Mathlib/Order/Disjoint.lean:75–88`, and [`Mathlib/Algebra/Order/Floor/Div.lean:121`](https://github.com/leanprover-community/mathlib4/blob/25af27fb7047bced697eba2c9c7932584be12c21/Mathlib/Algebra/Order/Floor/Div.lean#L121). For the empty-region distinction, `[5,5)` is set-disjoint from `[0,10)` while neither `5 ≤ 0` nor `10 ≤ 5` holds.
[^11]: Lean, tag `v4.36.0-rc2`, [`src/Init/Data/ByteArray/Lemmas.lean:98–116`](https://github.com/leanprover/lean4/blob/v4.36.0-rc2/src/Init/Data/ByteArray/Lemmas.lean#L98), append size/access lemmas, and 132–172, extraction/splitting lemmas; [`src/Init/Data/Array/Sort/Lemmas.lean:162–169`](https://github.com/leanprover/lean4/blob/v4.36.0-rc2/src/Init/Data/Array/Sort/Lemmas.lean#L162), merge-sort permutation and size.
[^12]: Local measurement, 2026-11-11, `du -sh .lake/build .lake/packages` in `/home/connorbaker/Packages/mathlib4` after cache retrieval for these and earlier probes. Existing cached dependencies were reused; no clean-room cost experiment was performed.

[^13]: Local checked artifact, [`new-design-probes/DependentDescription.lean`](new-design-probes/DependentDescription.lean) and [`DependentDescription.log`](new-design-probes/DependentDescription.log), pinned Lean/mathlib as above. The log records all guards, native byte reconstruction, twelve theorem/axiom reports, source size, timing, reproducible import setup, and limits. Its restriction operation is mathlib [`Logic/Equiv/Basic.lean:306–311`](https://github.com/leanprover-community/mathlib4/blob/25af27fb7047bced697eba2c9c7932584be12c21/Mathlib/Logic/Equiv/Basic.lean#L306).
[^14]: Local checked artifact, [`new-design-probes/ScalarDescription.lean`](new-design-probes/ScalarDescription.lean) and [`ScalarDescription.log`](new-design-probes/ScalarDescription.log), pinned Lean/mathlib as above. Existing numeric constructor: mathlib [`Logic/Equiv/Fin/Basic.lean:330–352`](https://github.com/leanprover-community/mathlib4/blob/25af27fb7047bced697eba2c9c7932584be12c21/Mathlib/Logic/Equiv/Fin/Basic.lean#L330), `finProdFinEquiv`; wrapper inverse laws: Lean [`Init/Data/UInt/Lemmas.lean:534–544`](https://github.com/leanprover/lean4/blob/v4.36.0-rc2/src/Init/Data/UInt/Lemmas.lean#L534).
[^15]: Local reproduction script [`new-design-probes/reproduce.sh`](new-design-probes/reproduce.sh), syntax-checked and executed with the pinned mathlib checkout and RC toolchain; successful complete output [`reproduce.log`](new-design-probes/reproduce.log). Generated oleans use a fresh temporary import directory; no production reader or translator is invoked.
[^16]: Local [`SharedDefinitionEquiv-axioms-metrics.log`](new-design-probes/SharedDefinitionEquiv-axioms-metrics.log), original source plus five axiom queries, and the per-module logs cited above. Timings are `time.perf_counter` wall durations around full-source Lean subprocess checks.
