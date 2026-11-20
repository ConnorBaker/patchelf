# Source-qualified publication with ordered OS program payloads on 8d249626

On the admitted AArch64 family, the source-qualified publication proof now accounts for the payload guard the ordinary command executes. The guard compares payloads in program-header order and includes their program types. Its production definition excludes GNU_STACK and GNU_RELRO. The proof obtains the emitted view from the same scalar record qualification used for the path write. It carries the forward and reverse payload facts into setting and the independently invoked removal. The original four accepted 1541-index files and the rejected 512-byte DYNAMIC classification still agree with the previous proof. Twenty separate ordinary process observations and all eight emitted file digests match. [Executable observations](legacy-five.json) · [Caller, matched guard interventions and scope](../)

| Compiler-selected root | d650 modules / physical | 8d249626 modules / physical | 8d249626 nonblank |
|---|---:|---:|---:|
| Production Main | 93 / 28,532 | 94 / 28,621 | 25,617 |
| OriginalNativeSet | 116 / 30,035 | 143 / 31,535 | 28,295 |
| NativeBoth | 138 / 30,974 | 146 / 31,599 | 28,352 |
| PrintedWitness | 144 / 31,282 | 151 / 31,843 | 28,578 |
| ElectedCommands | 151 / 31,781 | 157 / 32,144 | 28,848 |
| ElectedCommandsMain | 152 / 31,793 | 158 / 32,156 | 28,860 |
| All ten roots | 155 / 31,990 | 161 / 32,353 | 29,042 |

The ten-root union grows by 89 production lines and 274 research lines. The original lower NativeSetFile publication API now needs the additional retained-payload witness. Its public source-qualified caller derives that witness from the original resources, which accounts for much of the larger OriginalNativeSet import graph. The result proves a stronger retained observation. The figures include the same two external Cli modules. MixedPathIO has a separate 94-module, 28,580-line cone. Its 28 source lines, the nine-line OS diagnostic, and the 44-line relocation comparison are outside the ten-root union. [All comparable roots](whole-cost.json) · [Mixed and earlier roots](legacy-plus-mixed-cost.json) · [Hash and source inventory](inventory.json)

Lean 4.29.1 reports 351 direct project imports and 4,885 transitive pairs. This verification compared the actual compiler import order, all emitted facets and their consumed sources against the d650 graph. Nineteen research modules retain matching ancestry. The other 48 compiled with warnings as errors and 200,000 heartbeats. All 3,239 transitive input-facet sets used in those builds match the final graph. The initial executable-publication proof broke at NativeSetFile, then at NativeElectedFlags. Their corrected sources ran through the same dependency scheduler before their callers were accepted. A separate Lean kernel process replayed NativeBoth, PrintedPublication, ElectedCommands, ElectedCommandsMain and MixedPathIO. [Complete source, compiler order and facets](whole.json.gz) · [Original fresh compiler bindings](fresh-inputs.json.gz) · [First failure](initial.log) · [Second failure](second.log) · [Kernel replay](kernel.log) · [Axiom reports](axioms.txt)

The native input is the completed 8d249626d14930a1ebecb24fc5f202076a2e6d31 product, SHA-256 499889bd2d000a01705cbb89fb8c66d6054fa4597dc456502951e57474cc690e. Its producer rebuilt 48 of 104 project modules from the 4a467e7f native package. This verification reread 716 product facets, 5,559 original compiler importer bindings, and 95 linked inputs, using source hashes from Git. Every recorded input exists. [Native source, setup and linker evidence](product.json.gz)

## Reproduction

Start from the [verified d650 parent stage](../../verification/) with its src and olean directories, the built 8d249626 native Lean package and original native bindings.json, plus the pinned 4.29.1 SDK. From the directory containing this README, the following command verifies inputs, restores the twelve changed or new research sources, recompiles the affected callers, and checks the resulting graph against the published digest for every module. Use a fresh directory for output.

```sh
python3 portable.py --sdk "$LEAN_SDK" --parent-stage "$D650_STAGE" \
  --parent-graph ../../verification/whole.json.gz --product "$NATIVE_8D/lean" \
  --native-receipt "$NATIVE_BINDINGS" --sources ../source --out "$NEW_STAGE"
```

To check the product setup and link itself, run native.py with --previous and --product pointing at the built 4a and 8d Lean packages, --previous-bindings and --native-receipt at their original native receipts, and --out at a fresh gzip output path. This check uses the original compiler paths recorded by Lake. census.py can regenerate the root ledger from --deps on the compiled stage; pass the ten --root names in whole-cost.json. Baseline replay uses the preceding verification package's baseline-replay.py and the same five source files.
