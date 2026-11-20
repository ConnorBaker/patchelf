# Compiler census for the source-qualified fitting write

On production `9e5495de`, the executable `FittingCommand.qualifiedRun` computes a singleton write from the original file and requested literal spelling. Its result proves the selected path change with the retained observations, then relates the literal four-argument `runFlags` command to reading the original file and executing the specified output and warning actions. An environment can still fail a read, write or subsequent action. The qualifier currently requires an original RUNPATH with a sufficiently large exclusive slot. Its result concerns this fitting family. [Command and source conditions](../../typed-fitting/ordinary-output/public-command/README.md) · [Literal command](../literal-run/README.md)

| Actual compiler root | Research modules / physical / nonblank | Production modules / physical / nonblank | External Cli modules / physical / nonblank |
| --- | ---: | ---: | ---: |
| `FittingPublic` | 96 / 7,015 / 6,473 | 110 / 33,490 / 30,161 | 2 / 1,778 / 1,604 |
| `FittingQualifiedRun` | 103 / 7,324 / 6,761 | 110 / 33,490 / 30,161 | 2 / 1,778 / 1,604 |
| `InspectQualified` command-line comparison | 104 / 7,335 / 6,772 | 110 / 33,490 / 30,161 | 2 / 1,778 / 1,604 |

The formal command result reaches 215 files, 42,592 physical and 38,526 nonblank lines including Cli. The 11-line comparison driver reuses the full result and compares the computed bytes with a separately supplied normal executable output. Counts include every project source and external Cli import reported by the compiler. The pinned SDK contributes 13 distinct modules at the direct import boundary. SDK sources, C support, native object files and test drivers outside these roots have separate scopes. These totals measure reachable source. They do not establish a source reduction against an earlier command with different guarantees. [Module and root totals](verification.json) · [Exact sources, dependencies and compiled facets](sources.json.gz)

## Reproduction

Use Lean 4.29.1 on AArch64, compiler commit `f72c35b3f637c8c6571d353742168ab66cc22c00`. The source resolver uses commit and repository-relative path for 100 research files, the production commit for 110 files, and Cli commit `7802da01beb530bf051ab657443f9cd9bc3e1a29` for two files. Three inherited research sources were available in proof staging without individual tracked source files. Their exact text is archived and checked against both source and artifact hashes. The supplied patchelf object database must contain the portfolio of local research commits recorded in the roster. [Fallback source texts](fallback.json.gz)

With the frozen compiler library at `LIB`, the following command reconstructs and checks the full source, every selected artifact facet, source-line totals, SDK imports and project imports. It can replay the kernel on all 103 research modules.

```sh
python3 replay.py --repo "$PATCHELF" --cli "$LEAN4_CLI" --sdk "$SDK" \
  --lib "$LIB" --out "$NEW_DIRECTORY" --kernel
```

The same script accepts `--build --lib "$PRODUCTION_LIB" --cli-lib "$CLI_LIB"` to compile research modules in dependency order on the pinned, built production package. Independent verification here used the frozen artifacts, a strict rebuild of the nine affected roots and their users, and kernel replay throughout. A second full cold production build was outside this comparison. [Replay script](replay.py)

## Binding and integration checks

* Compiler `--deps` gave 471 direct and 7,733 transitive project/Cli module relationships for the formal top. All 557 available selected compiler facets matched their stored digests. Across the two original 9e production trees, all 448 selected production/Cli facets independently matched.
* Reconstructing each producing wrapper's import order gave 182 matching direct non-SDK imports for the research modules. These reconstructed searches describe the frozen stages. The historical 49-module handoff supplied separate recorded import hashes for 44 overlapping source-and-artifact-identical modules. One historical reference from `SelectedSections` to `RoleWalk` selected an earlier artifact. Strictly recompiling `SelectedSections` on the actual merged `RoleWalk`, then rebuilding its selected reverse users, reproduced the final artifact hashes. Nine strict recompiles including the final uniform/literal roots matched byte for byte. The kernel replayed all 103 research modules in the same flattened environment. [Research import bindings](bindings.json.gz) · [Verification records](verification.json)
* A first joint elaboration failed because `FitElection` and `FitJoin` introduced the same `VersionSupport.Fitting.sourceRole.match_3` into one environment. The final command uses `FitJoin` and imports the required source action through `FittingResume` and `FittingAtState`. The standalone `FittingOrdinary` comparison could succeed despite that failed join. The recorded final compiler closure excludes `FitElection`. [Initial compiler diagnostic and final roster](verification.json)


The separately compiled comparison driver admitted the installed Nix executable and libnixstore on the original 703- and 537-byte requests. It selected one physical write apiece. Both complete images, 8,288,104 and 10,939,616 bytes, matched the independently produced normal 9e outputs. This replay computed bytes and compared files. The literal native command and its destination side effects were exercised separately in the original command packet. [Independent replay](controls.json) · [Normal command results](../literal-run/expected.json)

The two production trees compared here both select 9e. The recorded original 9e build checked 6,921 compiler bindings across 117 module setups. This audit directly rechecked the 448 facets used by this particular command against the second tree; the original broader build retains its separate attribution. [Production parent receipt](product-parent.json)
