# Qualification of the explicit page-size domain

The tested native is `b929868c47d86d20dd1f38e62c26192eb387b12c944dfdf5c2015c8a5f816fe2`, built from the tagged preview at `22c738323` with two changed Lean sources. Both source digests and the executable digest were verified before the comparisons. [Exact subject](subject.json) · [Driver and receipt hashes](results.json)

| Observation | Candidate outcome |
| --- | --- |
| Fixed upstream suite, ordinary AArch64 PATH | All 74 verdicts matched the tagged preview. Both passed 63, skipped 10 and failed `invalid-elf.sh`. Pinned C++ passed 64 and skipped 10. The version-definition script skipped on all three. [Per-test logs and fixtures](fixed.json.gz) |
| Stock `verdef-relocate.sh` with LLD on PATH | The default GNU, LLD, BFD and gold iterations completed. On LLD the original version-definition address 2,098,136 became 2,230,112, matching the elected section. The edited file accepted the requested path and returned 42 from `exported_api@MYAPP_1.0`. All four output files matched the preview byte for byte. [Stock test and actual lookups](lld.json.gz) |
| Maintained calls | The candidate matched the preview in argv, exit status and output digests of all 251 invocations, including 52 editor calls and six Nix scanner calls. The ordinary host comparison passed. [Recorded processes](maintained.json.gz) |
| Foreign guests | The comparison with i386, ARMhf, armeb and big-endian AArch64 guest execution enabled matched the preview’s exit status, stdout and stderr. [Guest tools and result](guests.json) |
| Nix libpng | SHRINK published the same file as the preview and retained `$ORIGIN/lib`. Before and after moving the directory the client decoded pixel `112233ff` and bound `inflate` and `zlibVersion` to its private zlib 1.3.1. [Input, output and runtime bindings](nix.json) |
| Conda | A fresh conda-build run used the candidate for package fixup. The installed and moved executable each loaded the private provider and returned 73. Removing the provider gave exit 127. Restoring it and installing in a second prefix both restored 73. The recipe ran separately against the historical Lean and pinned C++ controls. [Build calls, archive contents and processes](conda.json.gz) |

These profiles establish retention against the tag. The explicit page-size change has a separate experiment comparing the source construction, emitted files and running packages. [Page experiment](../compare.py)
