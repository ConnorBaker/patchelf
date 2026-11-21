# External command proofs on the shared EOF placement

The combined i386 and MIPS public proof compiles on product ad5f4ea96c8679ba6a978bda009c366d1b708d87. Its only shipping difference from 12b5c9f2 is GrowEOF.lean, which loses 148 physical lines. The common caller also admits the separately established standalone MIPS SET theorem through six additional modules. The three requests have independent original ELF inputs. The shared pair quantifies over the same filename and text witness, and the standalone MIPS file theorem retains the operating-system actions conditional on the actual input read. [Three-command Lean client](ThreeCommands.lean) · [Parent source revisions](sources.json)

| Reachable source | Modules | Physical lines | Nonblank | Direct project imports |
|---|---:|---:|---:|---:|
| i386Ordinary | 198 | 36,428 | 32,779 | 430 |
| mipsGrouped | 227 | 37,924 | 34,171 | 485 |
| mipsOrdinary | 196 | 36,461 | 32,807 | 431 |
| pairAndLibrary | 279 | 45,390 | 41,071 | 645 |
| sharedPair | 267 | 40,135 | 36,237 | 565 |
| threeAndLibrary | 286 | 45,673 | 41,335 | 663 |
| threeClient | 274 | 40,418 | 36,501 | 583 |
| threeEndpoints | 272 | 40,382 | 36,470 | 579 |

All 210 source, artifact and facet bindings in the joined library/i386 tier were checked. The previous research build had been retired, so the 69 other modules of the 279-node comparison were recovered from their recorded source digests and compiled once. The standalone MIPS cone added six modules. One further module uses the actual three results together. Every project import was measured with Lean's dependency reporter. Nine kernel checks include the old public entry points, the standalone MIPS file theorem and the two- and three-command clients. [Complete ledger](bindings.json.gz) · [Native source comparison and counts](native-and-cost.json)

The same eight ordinary i386 Main calls match their recorded outcomes. Four published files exactly match their source-qualified predictions. Two existing-path requests succeed outside the qualifier. Two longer requests refuse without changing destination bytes or mtime. The MIPS grouped qualifier and actual Main again agree in all 32 cases, including eight byte-7 conflicts with an unchanged destination. On the standalone MIPS sources all 16 source classifications agree, including six expected refusals. All ten admitted files match the recorded full-file hashes and actual Main output. The standalone MIPS conclusion covers the qualified same-spelling profile and the conditional file-handler action in FileSpec. The literal command-line evidence for the ten successful calls is finite. [Control summaries](controls.json) · [Standalone observations](standalone-cases.log) · [Actual standalone Main calls](standalone-main.log)

The independent native manifest covers 155 modules. All 153 tracked source digests match, and both external Cli source digests match the native manifest’s exact Cli commit. All 155 transitive import sets and all 153 recorded imported IRs match the proof compilation. The native manifest omits the IRs of the two root modules. The native owner ran the complete suites on that executable. [Independent native build, encoder tests and suites](../../shared-placement/native-ad5f/README.md)

For a source replay, supply the verified 210-module joined tier and an existing git repository containing the pinned Lean Cli package. The script checks every borrowed source and facet, materializes the remaining proof sources, compiles each once, and compares the complete output ledger. It removes its temporary directory on exit.

    python3 replay.py --repo /path/to/patchelf --peer /path/to/joined/210/lib --sdk-bin /path/to/lean-4.29.1/bin --cli-repo /path/to/lean-cli
