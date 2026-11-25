# Qualification of the least-common-multiple placement

The tested ordinary native is `16beb0d6701ddc89fa4f20f5e22c0765dd73a727140a8c1ac4a4c5831d9cb5e1`. It reproduces the tagged preview’s stock LLD pass, fixed-suite verdicts and maintained package observations. The placement change is exercised in the explicit page-size experiment. [Subjects](subject.json) · [Run and driver hashes](results.json) · [Page-size controls](../../compare.py)

| Measurement | Observed result |
| --- | --- |
| Fixed upstream suite | Candidate and preview each passed 63, failed `invalid-elf.sh` and skipped ten. The C++ reference passed 64 and skipped ten. [All 74 verdicts, logs and fixture digests](fixed.json.gz) |
| Stock version-definition script with LLD supplied | Default GNU, LLD, BFD and gold all completed in one invocation. On LLD the version definition moved from 2,098,136 to 2,230,112. The dynamic operand reached the moved section and `exported_api@MYAPP_1.0` returned 42. The edited files for all four linkers matched the tagged preview. [Per-linker observations](lld.json.gz) |
| Maintained comparison and native host | All 251 subprocess invocations matched the preview under the same paths, including 52 editor calls and six scanner calls. The separate AArch64 host comparison passed. [Trace](maintained.json.gz) |
| Foreign guests | The i386, ARMhf, armeb and big-endian AArch64 comparison completed with the tagged preview’s output and exit status. [Guest results](guests.json) |
| Nix libpng | The edited library kept `$ORIGIN/lib`. Before and after moving the package, the client decoded pixel `112233ff` using its own zlib 1.3.1. [File and binding observations](nix.json) |
| Conda | Installation, move and reinstallation each loaded the private provider and returned 73. With the provider withdrawn the moved executable exited 127. The separate historical Lean and pinned C++ control builds produced the same runtime results. [Builds, archive contents and processes](conda.json.gz) |
