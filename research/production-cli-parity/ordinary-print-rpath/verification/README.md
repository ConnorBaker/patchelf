# Compiler and native publication verification

The final 3deda9ab ELF has SHA-256 744f7960c979e1adfe4dda23960f59c01579e20927d82caae46c6aceb5b317c6. Its linked product consumes 91 project C objects, the two pinned external Cli objects and the unchanged POSIX support archive. Its compiled Lake tree contains 103 project module setups. Comparing these separately matters because the built aggregate library contains modules outside the executable's dependency graph. [Product sources, setup inputs and link trace](product.json.gz)

The compiler rebuilt PrintedRunpath, Flags and Main. Across all 103 setups, 709 registered build facets and 5,466 original setup artifact bindings matched. Each unchanged setup, product facet and Git source matched the 744d predecessor. Each changed setup selected the actual target build's import products. The support library, manifest, toolchain, package version and external Cli link objects also matched. The initial verifier treated every compiled module as a linked object and failed at the detached Patchelf library aggregate. The corrected check compares the predecessor's actual linked module set plus the newly linked PrintedRunpath module. [Verifier](product.py)

| Root | Modules | Physical lines | Nonblank lines |
|---|---:|---:|---:|
| 3deda9ab production Main and imports | 93 | 28,551 | 25,573 |
| PrintedRunpath reader and imports | 11 | 3,482 | 3,069 |
| Recompiled OriginalNativeSet | 116 | 29,998 | 26,893 |
| Recompiled NativeBoth | 138 | 30,937 | 27,767 |
| Recompiled PublicWitness | 139 | 31,001 | 27,827 |
| PrintedPathIO | 93 | 28,514 | 25,540 |
| PrintedPublication | 143 | 31,181 | 27,991 |
| PrintedWitness | 144 | 31,245 | 28,051 |
| Union | 146 | 31,378 | 28,173 |

The 744d predecessor's OriginalNativeSet, NativeBoth and PublicWitness used 29,934, 30,873 and 30,937 physical lines, respectively. Each root now imports the additional 64 production lines through Flags. NativeSetFile and the three dependent roots compiled from unchanged research source. The six additional research modules establish and exercise the print result. The 43 reused research modules matched the predecessor's source, compiler imports and artifact facets over their entire project ancestry (1,142 module comparisons). The eight-root union contains 319 direct and 3,492 transitive project import pairs. All figures include external Cli where imported and exclude SDK source. SDK imports and project imports retain the order reported by the compiler. [Per-owner costs](cost.json) · [Exact source, imports and facets](proofs.json.gz) · [Kernel replay](kernel.log)

PrintedPublication consumes the actual source-qualified publication theorem, obtains the original, edited and removed observations, and relates the normal reader to those bytes. Printing to a handle and publishing to a filesystem remain environmental IO actions. The witness and kernel evidence have distinct roles; only the witness executes on the concrete source family. [Theorem axiom audit](axioms.txt)

To verify a built product, run product.py with --previous and --product pointing to the two Lean package directories, --previous-bindings pointing to the 744d provenance receipt, and --out naming a new gzip file. This check uses the original compiler setups, so their recorded import artifact paths must resolve. To verify the proof replay, run census.py with --sdk, --stage, --product, --baseline and --out. The research stage contains src/ and olean/; the baseline is the joined-744d sources.json.gz. Compare the generated JSON after decompression with the corresponding committed ledger. [Compiler census](census.py)
