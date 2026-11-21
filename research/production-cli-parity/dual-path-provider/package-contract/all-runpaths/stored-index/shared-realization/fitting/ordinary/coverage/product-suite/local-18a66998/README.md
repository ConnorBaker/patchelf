# Complete local suite on 18a66998a

The unmodified `lean/tests/run.sh` discovered all 87 cases in the selected integration tree. It passed 86, failed zero and skipped one. Every preceding case retained its script digest and its result. The version-section-references case skipped because the available linker did not relocate the version definitions. Its diagnostic matches the preceding run.

The runner executed `73-cli-split-bss.sh` and reported PASS. Its fixture reconstructs the exported 2 MiB object's bytes from declared LOADs in program order, including file backing and zero-fill, before and after the successful ordinary FORCE command. On the mixed file/zero control this native took the permitted diagnosed refusal and preserved the destination sentinel and mode. The per-case log, selected test-tree hash, fixture and tool hashes, and all 87 named verdicts are recorded in local.json.gz. The top-level output is in run.log.

The native is the previously verified `9e367fdcdb5183cdd289ae573e88d40444229c2ddd25ae2ae48602869d3f58ab`. Compared to its source, the selected revision changes three documentation files and adds the case script, fixture driver and compressed specimen. The earlier matched upstream and installed-file results remain in the [86f63 suite receipt](../zero-extent-86f63c64/README.md).

From an isolated extraction of `git archive 18a66998a lean/tests tests` with the previous native, C++ reference and qemu-x86_64-static restored, the runner command is

```sh
PATCHELF_BIN="$EDITOR" PATCHELF_REFERENCE="$REFERENCE" PATCHELF_C_BIN="$REFERENCE" \
PATCHELF_UPSTREAM_2B4B49D="$REFERENCE" PATCHELF_TEST_LS_RUNNER="$QEMU" \
PATCHELF_TEST_LS=/nix/store/2gfxiwls9hbgwdwcy43mprchwsq36mg6-coreutils-9.11/bin/ls \
./lean/tests/run.sh
```
