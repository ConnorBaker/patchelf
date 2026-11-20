# Reopening the original bounded print sequence on 4a467e7f

Four 1541-index originals still qualify for setting GLIBCXX_3.4.32, reopening the printed result, removing the requested path, and reopening again. The fifth original, with a 512-byte DYNAMIC declaration, still fails source qualification. The original-file proof and each of the twenty ordinary processes produced exactly the same statuses and output streams as the predecessor. The eight emitted file hashes also matched. These runs use the named-validation source profile of the existing theorem. The stronger, separately elected source profile has its own caller. [Five original inputs and normal processes](baseline-five.json) · [Stronger caller](../../../joint-elected/)

The unchanged publication theorem consumes a revised NativeValidation proof. Its old validation proof failed when it unfolded the revised production validator. The replacement shares the original-source model and computed parsed image between the named checker and the checker for independently elected pools. The existing source_publish_both and source_publish_print statements are unchanged. A second kernel process replayed both modules and Lean reported only propext, Classical.choice and Quot.sound. [Revised proof](NativeValidation.lean) · [Kernel replay](kernel.log) · [Axioms](axioms.txt)

The executable comes from product 4a467e7f. The native build uses 5bcfa3e0 as its predecessor. Its 103 module setups comprise 41 fresh and 62 inherited. Verification rehashed 709 available facets, 5,466 compiler input bindings and 94 linker inputs. The proof comparison starts from 6ee92e90. Of the 53 research modules, 25 required recompilation and 28 reused their transitive sources and artifacts. Across eight public roots, Lean reports 146 modules, 319 direct imports and 3,492 transitive import pairs. [Native link and source receipts](product.json.gz) · [Proof sources and bindings](proofs.json.gz)

| Root | 6ee92e90 physical lines | 4a467e7f physical lines |
|---|---:|---:|
| Production Main | 28,552 | 28,532 |
| NativeBoth | 30,938 | 30,959 |
| PrintedPublication | 31,182 | 31,203 |
| PrintedWitness | 31,246 | 31,267 |
| Full union | 31,379 | 31,400 |

The shared validator proof adds 41 research lines. The production Main cone drops 20 lines. The counts include the external Cli dependency once per root. [All roots and separate owner totals](cost.json)

To reproduce, give reverse.py an explicit Lean 4.29.1 SDK, the validated 6ee92e90 proof stage, that stage's proofs.json.gz, the built 4a467e7f Lean product and an empty output stage. The script applies the single changed research source shipped here. Recompute the graph with census.py using the same SDK, product, baseline and newly built stage. product.py checks the original two native package directories, their build receipts and compiler setup inputs. baseline-replay.py accepts the five-case source directory containing inputs.json, the frozen executable, the lean executable, the new proof stage, the prior five-case evidence JSON and a fresh output directory. It compares each output to the predecessor and verifies the input file after execution. [Predecessor proof stage](../../verification/README.md) · [Original witness and fixtures](../../../proofs/)
