# Complete command measurements on 7a3a11569

The proof-directed validator reduced the complete `validate` command time on both emitted libzstd files in all six paired runs. Median paired wall time fell 17% on OS40 and 13% on OS43. Median process CPU fell roughly 2.6 ms on each. The actual FORCE edits were more expensive and their wall-time distributions crossed a ratio of one. On OS40 the prior and candidate used 867 and 869 ms of child CPU. A reliable speedup for the complete relocation command remains unestablished. The isolated validator benchmark measured a larger effect. [Whole-command samples, outputs and diagnostics](samples.json.gz) · [Isolated native measurements](../../native/README.md)

| Command and input | Wall ms, prior / candidate | Paired wall ratio, median [IQR] | Child CPU ms, prior / candidate |
| --- | ---: | ---: | ---: |
| version | 32.3 / 28.2 | 0.971 [0.840, 0.982] | 22.5 / 21.6 |
| validate 40 | 43.6 / 37.0 | 0.951 [0.823, 1.000] | 28.4 / 26.2 |
| validate 43 | 38.8 / 35.6 | 0.902 [0.872, 0.981] | 28.2 / 25.9 |
| validate out40 | 37.2 / 31.1 | 0.834 [0.798, 0.880] | 28.5 / 25.9 |
| validate out43 | 34.3 / 29.1 | 0.868 [0.827, 0.890] | 28.4 / 25.8 |
| validate new29 | 42.1 / 31.3 | 0.902 [0.813, 0.982] | 23.5 / 22.0 |
| validate overlap | 28.9 / 31.7 | 1.047 [0.954, 1.123] | 23.3 / 22.0 |
| validate new29.run | 31.1 / 33.0 | 0.979 [0.900, 1.034] | 22.8 / 22.1 |
| normal 40 | 157.7 / 114.2 | 0.857 [0.659, 0.894] | 92.1 / 89.2 |
| FORCE 40 | 1984.6 / 1889.6 | 0.915 [0.783, 1.052] | 866.6 / 868.8 |
| normal 43 | 198.7 / 188.1 | 0.967 [0.897, 0.994] | 123.7 / 122.0 |
| FORCE 43 | 209.6 / 198.6 | 0.979 [0.803, 1.237] | 124.2 / 121.5 |
| normal new29 | 42.5 / 40.6 | 0.980 [0.797, 1.091] | 28.7 / 27.3 |
| FORCE new29 | 48.2 / 42.1 | 0.908 [0.843, 0.969] | 33.0 / 31.9 |

The two normal AArch64 executables ran all 14 cases with one warm-up per executable and six measured pairs per case. All 196 invocations matched the expected status, exact stdout and stderr, and destination bytes where applicable. A refused edit also preserved the destination inode, mode and mtime. The schedule shuffled cases across rounds and balanced which binary went first. Elapsed time covers process launch, dispatch, read, computation, writes and process exit. Input preparation, file hashing and sentinel checks occurred outside that interval. User plus system CPU came from the child resource-usage delta. CPU affinity was limited to CPU 17. Other host activity continued, while the parallel candidate suite excluded CPU 17. The separate `--version` row includes startup, flag dispatch and printing. Timing ratios come from paired observations, so their medians can differ from the ratio of the two columns of medians. [Benchmark and argv](benchmark.py)

The `validate` command interprets a successful byte result with `parseLoadable` and checks section names. Both linked executables call `validateBytes` and `parseLoadable` on that route, as disassembly in the receipt shows. Their default validations reject both the declared overlap and the new29 unforced output with the respective exact errors. The unforced `RIGIN` edit on new29 wins through the independently elected pools and writes the previously verified bytes. FORCE on the same source reports the dynamic string-table bounds error. Unforced OS40 refuses the changed OS payload, while FORCE publishes the fallback. These differences are observable across both complete executables. [Complete validation law](../../README.md) · [Alternate-pool fixture and consumer](../../../../../../../../../../../../../../wire-validity/ordinary-599/README.md) · [Results](samples.json.gz)

To reproduce, generate the package and initializer cases with the existing fixture script and the archived selected executable. Add the two new29 files with `new29.py`, then run `benchmark.py` with both normal executables, the candidate SHA, an eligible CPU and a fresh report path. The generator rebuilt both new29 files independently and matched the recorded input and output digests. No compiler or full product build is required for timing. [Package fixture recovery](../../native/cases.py) · [New29 fixture recovery](new29.py)
