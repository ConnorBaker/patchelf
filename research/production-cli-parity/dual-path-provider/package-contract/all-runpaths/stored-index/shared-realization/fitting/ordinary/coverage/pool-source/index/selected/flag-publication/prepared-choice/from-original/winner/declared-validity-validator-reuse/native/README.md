# Native cost of reusing the parser's validity proof

For the Conda OS40 and OS43 cases, the ordinary named-pool validator consumed about half as much time after it reused the successful parser's proof. Every timed invocation alternated between the original ELF and its actual published bytes. Both package groups improved in all 12 paired batches. Explicitly elected pools still need their own validity decision. Two elected-pool groups were slightly slower in this run. [Raw samples, input assignments and distributions](timings.json) · [All-input equality and source change](../README.md)

| Validation and alternating inputs | Prior µs per call | Candidate µs per call | Paired time ratio, median [IQR] |
| --- | ---: | ---: | --- |
| OS40 source / published | 2,590 | 1,368 | 0.527 [0.517, 0.537] |
| OS43 source / published | 2,594 | 1,359 | 0.527 [0.523, 0.530] |
| Initializer source / published | 383 | 205 | 0.540 [0.526, 0.551] |
| Declared overlap / published initializer | 383 | 202 | 0.519 [0.505, 0.549] |
| Named pool, malformed symbol / original | 287 | 203 | 0.704 [0.688, 0.735] |
| Elected 4/4, malformed symbol / original | 200 | 206 | 1.028 [1.003, 1.053] |
| Elected 4/17, same pair | 204 | 212 | 1.046 [1.027, 1.107] |
| Elected 3/17, non-STRTAB / non-STRTAB | 2.62 | 2.60 | 0.990 [0.982, 0.996] |

The paired native drivers share all 12 unaffected module objects and the exact driver object. All 13 original module C files and objects reproduce the selected production ledger byte for byte. Both builds use Lean 4.29.1's release Lake/Clang settings including `-O3 -DNDEBUG -DLEAN_EXPORTING`. The executable grows by 1,440 bytes. The compiled inner loop performs an input-index modulo, array lookup, and a call to the validator wrapper on each iteration. The drivers verify each input's complete expected diagnostic once per batch and its aggregate acceptance count inside each measured loop. [Build and bindings](build.py) · [Object hashes](bindings.json) · [Native-loop disassembly and flags](verification.json) · [Driver](Driver.lean)

Measurements used AArch64 CPU 17, with a 3.9 GHz maximum and the performance governor. Each round shuffled the group order. Each group alternated which driver ran first with six pairs in either order. Input reads and one diagnostic check per input happened before the monotonic timer started. Batch lengths were calibrated to about 100 ms for the faster version. Host contention produced outliers, particularly on sub-three-microsecond rejections. The benchmark covers native validation. Command dispatch, layout search, writing, and program execution have independent costs. [Schedule and timing code](bench.py) · [Frozen diagnostic discriminator](../diagnostics.tsv)

To repeat, supply the frozen source repository, its selected Main ledger, the Lean 4.29.1 SDK bin directory, the selected patchelf executable, the installed libzstd used by the package controls, and fresh output paths. The fixture generator reconstructs and hashes all inputs. The build constructs the validator closure once and rebuilds the affected module and driver for the candidate. All three scripts expose their required arguments through `--help`. [Fixture recovery](cases.py) · [Build](build.py) · [Measurement](bench.py)
