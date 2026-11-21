# Growing FORCE RPATH on 42 installed ELF files

Candidate `0739ebec9b03edebe37402f293ebdbf21099fbef` published 41 of 42 requested edits. All 40 previously successful 027b commands produced byte-identical files. The new success is Conda libzstd.so.1.5.7. The remaining refusal on the pathless Nix loader kept its destination sentinel and original diagnostic. The pinned upstream editor published all 42.

| Matched suite | Passed | Failed | Skipped |
| --- | ---: | ---: | ---: |
| Upstream, including the separately invoked invalid-ELF script | 65 | 0 | 9 |
| Repository | 85 | 0 | 1 |
| Seeded property cases within the upstream suite | 25 | 0 | 6 |

The 160 named verdicts, skip logs, invalid-ELF errors, 63 initial fixture hashes and local hello hash match 027b. All 86 repository scripts and 73 traced upstream scripts plus invalid-elf.sh have the same hashes. The property script needed 31 generated cases to execute 25 with seed 20261119 and the default, bfd and gold linkers. It skips a generated case when its original fails to compile or run. Its 25 passes are already represented by the single property-rewrite upstream verdict.

Five upstream tests require x86-64 Linux. The large-page case needs a 32-bit original. Two debugger-relative tests require MIPS_RLD_MAP_REL in the input. No available linker relocated the version definitions for upstream verdef-relocate or the local version-section-references test. These are the same environment exclusions recorded on 027b. Individual names and messages are in suite.json.gz.

## File and package observations

Both comparisons used the same 42 installed original SHA-256 values and the exact fourteen-byte operand `$ORIGIN/../lib` with `--force-rpath --set-rpath`. A fresh upstream/027b comparison reproduced every byte of the previously recorded results.json. All 41 candidate successes had exactly the requested tag and spelling and retained the original ordered nonpath string roles under the section-linked, mapped and section-named readers. The upstream results were also reproduced for every file. The moved libssl control called TLS_method and selected the package's private libcrypto. Withdrawing that copy selected the observed competing file.

On the genuine libzstd source `e7808cb1d5adf241cb251ac0cb0f3b4497f404880aca38338126d740e64d567f` the new file has SHA-256 `7cb3bc1b3985de149b016e8d6732fa12085b5ddd4c905a8439e820f6fe3362ee`. Its size is unchanged and its string pool moves from file offset 29,240 to 983,144. Independently loaded in fresh processes with immediate and lazy symbol binding, it returns ZSTD_versionNumber 10507. Both g_debuglevel and g_ZSTD_threading_useless_symbol read zero on the original, candidate and upstream outputs. These checks catch the prior rejected placement that exposed .comment as initialized object data.

The comparison establishes actual command outcomes and these file/package observations. The earlier 027b fitting predicate requires room in the original selected slot. Its proof alone cannot cover an eight-byte original and a fourteen-byte request that moves storage. A source-qualified publication theorem for the move must derive placement, cleanup licensing and final guards from original resources. This suite does not retarget the existing proof graphs. See the [prior fitting and growth results](../README.md).

## Replay

The selected 027b executable was restored and rehashed as `24c5d45c323c4708c37ae4f0d29211352d25c00e5406c436d95a7b0a8ee3e768`. The sole 312-job candidate native build is source 0739ebec9 and executable `01a64f02278ec3c2155dee63905855a9492d723ed3c46222b0312e82835fc399`. The C++ reference is 2b4b49d36, executable `48efde6a0b19fe6d6f371f770f2a67323b5c656fdb0cc93ea1217b3903ab4261`. The suite uses the ordinary test tree from the candidate revision, whose lean/tests tree equals 027b. The native editor is supplied to replay. It uses the AArch64 comparison host's existing fixture recovery kit, configured compilers and installed package manifest.

```sh
python3 replay.py "$REPO" "$CANDIDATE_EXECUTABLE_OR_ZST"
```

The two original fixture build paths under /tmp must be free because their absolute names occur in the fixture debug data. Replay reserves them exclusively and removes its generated directories on exit. The archived manifests record each result, full output hashes for the installed corpus, and script, fixture and tool identities. logs.tar.gz contains the ordinary harness summaries and literal invalid-input diagnostics.
