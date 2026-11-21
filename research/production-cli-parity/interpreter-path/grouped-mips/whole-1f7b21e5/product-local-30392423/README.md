# The product’s ordinary local test suite

Running `sh lean/tests/run.sh` from product `303924233674b121d832320344304d976c76211b` passed 80 cases, failed none and skipped one. The runner exited zero. Cases 60 and 61 ran inside that invocation from the selected tree. The original `60-cli-interpreter-views` regression also passed. The skipped `version-section-references` test found that the host linker's layout kept the version-definition address stationary; its comparison of version records and counts precedes the skip. [Per-case statuses, logs, fixtures and timed run](results.json.gz)

The executable SHA256 was `418aeaf9ab808ed5f023efe0d85787b339d065ac6450b95ef369c18c7f3c9def`, built on `1f7b21e5`. The complete tree comparison to the test-only 30392423 found one changed file, `lean/tests/cases/60-class-path-placement.sh`. The only changed hash among the 222 previously bound tracked inputs is that shell test. Both revisions have the same `lean/Patchelf` tree, `cb9cd4591b8155ac45a9df5aff060d2538d83354`. The product’s case 60 is identical to the previously verified revision at 608d6f6d; its case 61 is the strengthened version already tracked by 1f7b21e5. The historical 155-verdict comparison has its own pinned test sources and remains independently reproducible. [Historical suite and native binding](../README.md)

From a checkout with the research packet, run the following on the AArch64 verification host. The script extracts just the two test directories from the selected revision and runs the ordinary harness. It decompresses the verified native and restores one hash-checked x86-64 QEMU executable. The C++ reference, native C compiler and linker, and installed x86-64 coreutils fixture are the ones recorded in the receipt. The locally built hello fixture matches its prior SHA256. The script removes its temporary directory on exit. [Replay script](replay.sh)

```sh
sh research/production-cli-parity/interpreter-path/grouped-mips/whole-1f7b21e5/product-local-30392423/replay.sh "$(git rev-parse --show-toplevel)"
```
