# Rebuild and verification

The compiler selected 225 project modules for `D18FittingRun` under Lean 4.29.1, including 113 research modules, 110 production modules and two modules from the Cli dependency. Their sources contain 43,229 physical lines and 39,098 nonblank lines. The executable source-qualification probe adds one module and 16 physical lines. The preceding 9e literal root used 215 modules and 42,592 physical lines. Of the increase, 548 physical lines belong to the research cone and 89 to the production cone. The d18 contract additionally tracks each requested obsolete spelling on the input and its replacement on the output.

The bounded build compiled 100 research modules for the probe closure, including its proof roots. Ten research artifacts came from separately verified d18 builds. Each original dependency artifact matched the selected artifact and auxiliary facets. Four research artifacts retained their original transitive identities from 9e. The 112 production and Cli modules came from the frozen d18 build. The probe has 491 direct project imports and 8,010 transitive project dependencies counted once per importing module. Compiler-provided modules are recorded separately. The kernel accepted `D18FittingRun`. Lean reports only `propext`, `Classical.choice` and `Quot.sound` for both public endpoints.

`sources.json.gz` records exact source and artifact hashes, privately imported facets where present, and the compiler-derived dependencies for each module. `unchanged-source.json.gz` archives the unchanged research sources once. Changed and additional research sources are in the sibling `source` directory. `costs.json` distinguishes the actual run, proof and witness roots. `provenance.json` records original artifact checks for the ten d18 and four 9e imports.

Supply the already built d18 Lean project and matching SDK. The following command recompiles the research sources in a fresh directory, checks the actual dependency resolutions and runs the kernel checker. It leaves the production build untouched.

```sh
python3 verification/replay.py --sdk "$SDK" --product "$D18_LEAN" --out "$NEW_DIR"
```

With a verified research prefix, `--imports "$IMPORTS" --rebuild D18FittingRun` reuses the hash-checked lower modules and rebuilds the selected module and its dependents. The final replay used this bounded mode.

An initial staging attempt copied a primary artifact without its private facets. Lean refused to load it. The repaired stage copied all available facets before elaborating its dependents. Several 9e proofs also required source changes for the indexed version-reader interface. The proof-only intermediate with a second slot traversal and the old normalized-file parser trial are outside the final literal caller's closure.

Root subsequently replayed the clean-build mode against the bound d18 product. All 114 research modules including the witness driver compiled from the archived sources in a fresh research import directory. The verifier checked 226 modules including the driver and the kernel checked `D18FittingRun`. The 225-module source total above is the public proof without that driver.
