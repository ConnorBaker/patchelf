# Useful actual checked insertion

Independently useful source/request/resource conditions now imply success of the actual named insertion operation, whose result carries the existing checked `Effect`. This is Some insertion from a pathless source, with reuse enabled, for RPATH or RUNPATH including present empty text. It is a research implementation, separate from the production CLI.

The public declaration is [`ElfDenotation.TypedGapInsertion.realize_useful`](sources/UsefulInsertion.lean). Its inputs are `sourcePlacement? = true` and `UsefulInsertion` source resources. [`qualifyUseful`](sources/QualifyInsertion.lean) constructs that exact witness from source observations and independent numeric/collision conditions; it neither constructs nor accepts a target. The emitted Boundary, requested entries, versions, GNU View, elected watch/code/GOT and declared protections are derived through the actual readers and existing certifier/public operation. Source `scalarResources` and conservative geometry/noninterference/profile restrictions remain explicit.

## Build and replay

Use the pinned Lean4.36.0-rc2 SDK (`b35cb10c…`) and mathlib (`25af27fb…`). First reproduce the source-consistent185 parent using the [original archive](../../../reproduction.tar.gz) and its documented builder. That parent is a reusable prerequisite, not a collection of unrelated oleans. No binary in a private `/tmp` directory is a distribution dependency.

From this directory, supply the extracted parent bundle and its successful build explicitly:

```sh
python3 build.py --parent-bundle "$PARENT_BUNDLE" --parent-build "$PARENT_BUILD" \
  --evidence . --lake "$LAKE" --mathlib "$MATHLIB"
```

The wrapper checks the exact parent, assembles all129 pinned source overlays (102 local,27 relative to unchanged committed packages), and rebuilds every source-reverse dependent. Its output prints the new `Frozen source bundle` and `Source-reverse build` paths. Use those paths below; the original input is already in the assembled bundle.

```sh
python3 replay-useful.py --bundle "$BUNDLE" --build "$BUILD" \
  --lake "$LAKE" --mathlib "$MATHLIB" \
  --input "$BUNDLE/original-no-spare.elf" --out "$NEW_REPLAY_DIRECTORY"
```

This rehashes the complete source/artifact catalogue, executes the literal source witness and actual public operation for four requests, then checks exact output digests: RPATH/RUNPATH × `xxxxxxxx`/present empty. `/example` appears in other controls; it is not the nonempty request in this whole-witness replay. The fixture SHA is `a471922cf522134cbaa8d9d9140889bf4194e93cf02df5d65d99e1145fbb3635`.

## Verification and cost

The [independent seal](evidence/independent-verification.json) records313 modules,28,318 original transitive compilation bindings with zero mismatch,9,196 owned declarations audited with standard axioms, warning-free/default200k checks and legal joints. The final incremental steps were302 dependency modules, then303 public theorem,310 checker closure and313 literal witness closure; this is not a claim that root cold-built313 modules. [Four literal results](evidence/literal-four-replay.json), [root rehash/readelf receipt](evidence/root-byte-reader-receipt.json) and [source/path audit](evidence/package-source-audit.json) identify what each verifier actually checked. The [full original-binding audit](evidence/transitive-bindings.json.gz) and [final source catalogue](evidence/final-source-manifest.json.gz) are deterministic gzip copies; expanded hashes are in [package-source-check](evidence/package-source-check.json). `gzip -dc FILE.gz > FILE` restores their byte-exact JSON.

[Generated whole-source cost](evidence/bundle-final-source-cost.json.gz) counts313 selected modules at27,337 physical/25,166 nonblank lines. The theorem cone is268 modules/25,041/22,989; the qualifier cone277/25,489/23,402; the literal witness278/25,534/23,446. The normal typed CLI remains113/13,402/12,042, unchanged from212. Proof coverage has grown, not runtime concision. [Cost review](evidence/review313.md) separates retained historical sources, whole cones, evaluators and support; zero production retirement is inferred.

## Remaining scope

This closes the bounded Some/pathless/reuse=true useful public endpoint. None/removal, replacement and roundtrip for this writer, wider ELF/ABI and temporal loader semantics, upstream feature/interaction parity and whole implementation/proof concision remain open. Old210 removal uses a different writer. Existing `Effect` does not promise arbitrary opaque-payload equality or elimination of every obsolete Nix reference.

`entryMeaning` retains tag, optional text and a scalar canonicalized for text/DT_STRTAB/DT_STRSZ/DT_VERNEED. Its equality alone is not version/provider/relocation/loader preservation. Declared version/hash/context readers are separate consumed obligations. A literal whole-family positive demonstrates useful acceptance; it does not make conservative separation restrictions necessary conditions for every safe ELF.

A scheduled-output observer mask was rejected as source applicability and replaced by independent numeric source resources; see [classification correction](evidence/applicability-classification-correction.json). Independent source-schema collision agreement can still admit equal byte overlaps. [Consumer count incident](evidence/consumer-cost-prose-incident.json) preserves a draft43-line claim corrected to actual45/44 without changing the frozen proof.

Continue from the [compact current plan](../../../../../current-plan.json); this verified checkpoint does not finish the programme. The [normalized version-view alternative](../normalized-version-views/OVERVIEW.md) and ordinary placement-sharing experiment remain distinct comparisons.
