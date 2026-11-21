# Native comparison of the polymorphic path-reference action

Source `67ebc86f31a8fe78895b09354db19e3339d66e39` changes one line each in `ClassPlacement.lean` (259) and `ClassPathSlot.lean` (580). The ordered update now applies to optional names as well as concrete names. Both this product and its parent `aecca572` contain 35,204 physical lines across 122 tracked Lean files.

| Matched check on AArch64 Linux | Pass | Fail | Skip |
| --- | ---: | ---: | ---: |
| Upstream 2b4b49d3, 73 configured scripts plus the original invalid-ELF case | 65 | 0 | 9 |
| Current Lean project, actual `lean/tests/run.sh` | 80 | 0 | 1 |
| Upstream seeded property trials, included above | 25 | 0 | 6 |

Every per-script status matches the [aecca572 comparison](../native-aecca572/README.md). Both script inventories, all 63 top-level fixture hashes (including 58 ELF files), the local hello fixture and the configured tool digests matched. The upstream skips cover five x86-64 layouts, two MIPS fixture predicates, one ELF32 predicate and linker-dependent VERDEF placement. The local linker did not move the version definitions. The original invalid-ELF script passed. [Per-script statuses, commands’ source hashes and diagnostics](receipt.json.gz)

The 32 candidate commands all succeeded. Twenty use ordinary string operands and twelve use counted operands with an embedded NUL. Both modes and the ten file images are represented. All 96 records for candidate, f400 and pinned C++ matched the preceding run, including status, exact bytes, stderr, destination mode and independent ELF readback. The 20 ordinary string results also match the separately recorded public function predictions byte-for-byte. This comparison supplies runtime evidence for these inputs; the public proof’s dependency bindings are independently verified. [Original three-editor procedure](../native-aecca572/native-names.py) · [Public results](../proposal/public/outputs.json)

A clean source-only checkout of the pinned Cli dependency at `7802da01` and Lean 4.29.1 produced all 233 default Lake jobs. All 222 tracked inputs, 119 compiler setups, 7,152 compiler import bindings, 351 distinct imported artifacts and 108 link inputs were audited. The project import graph is unchanged. Nine imported artifact digests and three linker objects changed: ClassPlacement, ClassPathSlot and CLI.Flags. The native executable is archived locally at `~/.cache/patchelf-research/verified-native/08a46e0f7a43604c0512d64abea6147eb86c276bfc5144dc0acaca7da301df24/patchelf.zst`. Its decompressed SHA-256 was verified. [Full native binding record](bindings.json.gz)
