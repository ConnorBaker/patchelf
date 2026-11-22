# Independent loader-context challenge on 7a42

Actual normal native source `7a42dc63f01d38cd2071615a70e5900da80a5789`, executable SHA256 `b1b24e89d20fc2a3c58fb9c2e5e7c324007b43d9907cfbe90e30b7716a21fcc1`. No new product compilation. This receipt independently executes files copied by value from root, using the same native and pinned C++ `48efde6a…4261`. It supplements `../forward-interp.md` (source/recipe pinned at `ba069627f`); it does not replace its full comparison.

## Actual discriminators

* Installed Nix glibc2.44 original SHA256 `564e872167ba513129451a5b2d000fdd001c2db92cb9ddfd213473e2db5cc7e1` passes both `--verify` and actual private-provider guest (73). FORCE SET literal `$ORIGIN/../lib` (measured14 bytes) publishes output `085bd2ee…8ed28`; both clients then exit127 with the bootstrap RPATH assertion. An independently copied original with unrelated basename produces identical output and failure.
* Short `/x`, ordinary SET **and** FORCE SET, also publishes on this Nix original and the Ubuntu distro loader (`GLIBC2.39-0ubuntu8.9`). Each original passes both clients; all four edited loaders fail both clients with the RUNPATH133/RPATH134 assertion. Restricting only growing fallback is therefore not a general bootstrap solution.
* Fifteen paired native controls: tolerant original and policy0 boot43/probe47 before and after either editor's ordinary/FORCE SET. Strict policy1 boots43/probe47 before editing; both editors' outputs boot127 but continue to return47 from `dlopen`. Only one instruction byte distinguishes policy0/1. Metadata, actual PT_INTERP usability and successful DSO loading do not imply bootstrap tolerance.
* Changing the genuine glibc SONAME text yields `--verify`0 but a crashing unedited guest. This is preserved as an invalid positive control (`rename-source.json.gz`), not claimed as a safe alias.

## Exact source consumer and scope

The installed glibc2.44 archive and source hashes are already recorded in the original `coverage/pathless-loader/source-evidence.json`. `elf/rtld.c:545–548` selects its own bootstrap table using load address plus `elf_machine_dynamic()`, then calls `elf_get_dynamic_info(...,true,false)`. AArch64 `dl-machine.h:54–58` refers to hidden `_DYNAMIC`. `get-dynamic-info.h:131–135` requires both path tags absent for bootstrap/static-PIE bootstrap. Bootstrap further constrains FLAGS/FLAGS_1 to bind-now bits; a path-only check does not certify those or all loader behavior.

The original and emitted glibc files retain compiled ADRP/ADD bytes `040100f081603891` at VA0x1c2d4 (ADRP x4→0x3f000; ADD x1,x4,#0xe18→0x3fe18). Both retain PT_DYNAMIC VA0x3fe18/file0x2fe18. The output adds RPATH at that same compiled bootstrap root. This is not merely a disagreement between a re-elected section and the running consumer. `source-facts.json.gz` records ordinary file-backed coordinates; those finite decoded facts are not a theorem of arbitrary Linux mapping behavior.

All four defined-pool subjects12/36/37/40 already have path tags (29/15/15/15 respectively). Limiting newly enlarged fallback to original path occurrences retains their original profile, while refusing this pathless loader on that route. This is a supported-profile restriction, not a necessary ELF validity rule or complete bootstrap recognition. The separate explicitly enrolled bootstrap consumer API and producer rollback are owned by mode_eligibility; neither is proved by this test receipt.

## Recovery and replay

The authentic source guest/provider C files and glibc source evidence remain in the earlier `coverage/pathless-loader` packet. Root's freestanding paired-source recipe is `../forward-interp.{S,py}`. `copied-inputs.json` authenticates the eight copied root inputs. Extract the eight pinned originals from [the fixture archive](inputs.tar.xz) into a new directory. The guest has a fixed-size interpreter field, so use a short absolute scratch path such as a new child of `/tmp` for the command.

```
python3 paired.py /absolute/7a42-native /absolute/reference-patchelf /absolute/root-fixtures /absolute/new-scratch
```

The script patches only a distinct copied guest's PT_INTERP to its private runtime pathname, executes the real kernel client and separately dlopens each output. It requires AArch64 Linux. The original inputs are never modified; the output scratch is caller-owned. `paired-results.json.gz` preserves the executed commands/statuses/hashes (including the old temporary paths), not a claim that those paths persist. Remaining JSON receipts preserve the genuine, moved, short/distro and deliberately bad SONAME controls. No future-target-success premise, native theorem, whole suite, general ABI preservation or safety guarantee is inferred.
