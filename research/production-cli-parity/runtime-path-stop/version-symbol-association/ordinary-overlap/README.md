# An ordinary RUNPATH conversion can change a versioned call

Two AArch64 DSOs call `api@VERS_1` and return 35. Both search directories contain the same provider bytes, exporting `api@VERS_1` returning 35 and `api@@VERS_2` returning 88. The two original DSOs differ only in their `DT_VERSYM` pointer. Both their declared and loaded version tables initially contain the same five halfwords. On the overlapping input, ordinal 2 reads the low halfword of the RPATH tag. The original VERS_1 and VERS_2 requirement indices are 15 and 4, respectively.

| Ordinary setter | Disjoint | Overlap | Overlap with forced RPATH |
|---|---:|---:|---:|
| Upstream C++ | 35 | Guest SIGSEGV | 35 |
| Lean 055b7bcb | 35 | 88 | 35 |
| Lean ffeeac40 | 35 | Refused, destination preserved | 35 |

The normal `--set-rpath '$ORIGIN/new'` command on 055b7bcb moves the HASH row (tag 4) into the old RPATH row (tag 15). That changes ordinal 2's version lookup while the requirement records themselves remain intact. Both force settings succeeded for every editor on the disjoint input. To reproduce, extract the original `recorded-files.tar.gz` next to this directory from commit `95b4c910`. Run `python3 replay.py EXTRACTED OLD_LEAN NEW_LEAN CPP NEW_DIRECTORY` on AArch64 Linux. The clean replay reproduced the full JSON.

There is a constructive alternative for the overlap. The source already has a declared version table with exactly the original loaded halfwords. Setting the emitted `DT_VERSYM` pointer to this table preserves 35 under the requested RUNPATH. The ffeeac40 path checker accepts the repaired bytes, and repeating the actual command is a byte identity. The automatic ffeeac40 command refuses the original overlap. The separate alternative demonstrates feasibility within these source resources.

The ffeeac40 candidate compares each selected relocation's imported version binding across all registered loaded roles. For compound dependency replacements it resolves the source version slot using the requested substitution of the original provider names. Seven ordinary compound commands retain their intended providers, including option reordering, duplicate keys, cycles and ineffective substitutions. Existing high-address VERDEF acquisition, unsupported import classes and source-qualified success for the complete command remain separate scope limits.

Native SHA-256 is `d1d0d224adf744ae5a83d402d8797b1aaffc63f4d45ebe7c8c32860e7f28d278`. The full 229-job build checked 6,534 transitive compiler bindings with 29 modules freshly built and 86 inherited. The normal CLI imports 103 project modules and grew from 28,742 to 28,860 physical lines. The 128 historical command records match the parent exactly. The upstream suite passed 65 cases and skipped 9. The local suite passed 80 and skipped one. Six installed Nix cases and the augmented print-needed test passed. The 20 foreign raw/counting requests all succeeded with verified provider lookup, including both former ARMhf refusals. Suite and foreign evidence are in commits `597a632d` and `a25ff059`.
