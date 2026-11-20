# Generalized existing validity proof on f8

Product **e50e86a49f23531eb8b0138dd9c2a76806c9642f**, directly on authenticated **f8fa9433**, integrates the measured [comparison](../README.md) into the actual [original-source public endpoint](../../../production-cli-parity/path-version-needs/fitting-source-choice/mode-source/public/joined-f8/README.md) published at **0f36dc17**. Runtime definitions and the old `ElfFile.valid_mapDynamic` signature are unchanged. No native executable was built for this theorem-only successor.

`GrowEOF.valid_mapDynamicReads` generalizes the existing proof to preservation of NULL classification, string-reference classification and each string-reference value. Those are actual `ElfFile.IsValid` reads. The previous exact-tag lemma remains a wrapper; existing address/STRSZ callers compile unchanged. The source-valid retagging theorem now consumes that shared proof instead of copying it. The 34-line [RetagValid](../RetagValid.lean) preserves its previous declarations and types. Pool/geometry/model-decoder obligations remain explicit, including the actual `ModeImage.model` connection; no alternate validity model or future-validator applicability premise is introduced.

## Complete verification

- All **33 affected product modules** were rebuilt, including the library aggregator and actual CLI/Main. The 118 available compiler setups (one extra test root beyond the native parent's 117) yield **7,149 checked project import-facet bindings**. All source-reverse dependents were rebuilt; every retained product source/artifact and recorded compiler binding agrees with the authenticated f8 parent.
- All **72 affected research/public modules** compile with `warningAsError`; **47** research modules retain whole-transitive-identical source/artifact bindings. The complete three-root graph has **228 nodes, 487 direct project edges and 253 SDK edges**, all checked. This is source-reverse freshness, not 228 fresh builds.
- Independent kernel replay passes `GrowEOF`, `ModePublication`, `FileCommand` and optional `RawMode`. Six selected theorem/producer endpoints use only the standard three axioms.
- Actual `originalCommand` accepts four original source fixtures and emits all four exact expected byte arrays; two original sources refuse. Each source remains unchanged and both refused destinations retain their sentinels. Repeating the same six commands with the **unchanged frozen f8 native** gives four exact outputs and two safe refusals. These controls bind the established native comparator, not a newly linked e50 executable.

The first explicit extra-root `--wfail` build rejected **four pre-existing unused-variable warnings in unchanged `SpliceSimprocTest`**. Its log is preserved as `product-extra.log`. The complete same-root build passes normal warning policy (`product-warning-policy.log`); no unrelated test was edited. All changed proof and public research modules remain strict.

## Whole caller cost

| Selected source cone | f8 parent physical / nonblank | Successor physical / nonblank | Difference |
|---|---:|---:|---:|
| `ModePublication` (224 modules) | 41,769 / 37,805 | **41,590 / 37,626** | **−179 / −179** |
| optional `RawMode` (227 modules) | 42,061 / 38,055 | 41,882 / 37,876 | −179 / −179 |
| all 118 product Lean files | 34,968 / 31,490 | 34,979 / 31,500 | +11 / +10 |
| replaced research leaf | 224 / 218 | 34 / 29 | −190 / −189 |

No import is added or removed. Source qualifiers and the bounded public contract are unchanged: literal forced fitting requests, original validity, the established source/resource/ownership profile, original cache absence, and existing trailer restoration. Broader ELF/loader adequacy, a cache-bearing command theorem and whole-port concision remain outside this result. Generated C is identical for 31 comparable affected modules; `GrowEOF` C differs in compiler-generated local ordering, so no binary identity is inferred.

## Replay

Use the canonical parent archive `research-sources.json.gz` from `0f36dc17`'s `.../mode-source/public/joined-f8` packet. Run:

```sh
python3 replay.py --product LEAN_ROOT --sdk SDK_ROOT \
  --parent-packet F8_PUBLIC_PACKET --verify-existing COHERENT_IMPORTS
```

This audits all selected sources, SDK dependencies, all recorded project edges and all four available module facets. The recorded portable smoke exercises this exact existing-closure audit. `--stage NEW_DIR` instead reconstructs the canonical 119 research sources, substitutes the reduced leaf and strictly rebuilds all 119 against the fingerprinted product. That optional all-fresh replay mode is supplied but was not a second build in this receipt. The accepted run rebuilt the complete affected 72-module reverse closure, with 47 independently checked inherited modules.

`receipt.json`, compressed product compiler bindings, source/facet/dependency census, compilation records, cost deltas, literal/native controls and kernel logs preserve the exact tested selection. No complete environment or credential values are captured.
