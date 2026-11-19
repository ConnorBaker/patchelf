# Corrected compact-cache producer: independent replay

The frozen executable is built from
`3b5f6f9a8e90e8e9bf6d3dba2d345f8d0210ab2f`, SHA-256
`af8d54db24e33f31064078b4b36f68bcbe9c8b1cef63783164294e8c9813e75b`.
Its digest was checked before and after the tests.

| Distinct test corpus | Result |
| --- | --- |
| Original 73 official scripts, unchanged from 52c and ce64 |64 pass /0 fail /9 skip|
| Original 75 repository scripts, unchanged from 52c and ce64 |74 pass /0 fail /1 skip|
| Seeded property cases inside one official script |25 pass /0 fail /6 skip in 31 attempts|
| Augmented cache case59 at producer source `3b5f6f9` |45 controls pass|
| Later augmented case59 at `90c34b6`, identical to owner `76edac0` |47 controls pass|

These are separate overlapping corpora; their counts are not added together.
The historical cache script has 42 controls and a different digest from both
augmented versions. The 47-control version changes only test/fixture sources
relative to the frozen producer's runtime source. All three were exercised on
the **same frozen executable**. Exact script and fixture digests are in
[`receipt.json`](receipt.json).

Every original script name, source digest and status agrees with `52c` and ce64;
official dispositions also agree with native upstream `2b4b49d`. The nine official
skips retain five x86_64 host requirements, two absent MIPS dynamic entries,
one ELF32 fixture requirement and one unexercised version-definition relocation.
The local skip is the conditional version-definition relocation. Six generated
property candidates were unavailable at baseline compile/run time; these are
separate from the nine whole-script skips. All original fixture hashes, tools,
explicit hello/coreutils/emulator inputs, fixture path and property settings
match the preceding comparisons. No test expectation changed during replay.

## Regression and correction

The earlier compact producer `69cfff8` is retained as a
[failed checkpoint](../cache-placement-69cfff8/README.md): official 62/2/9 and
repository 73/1/1, despite its new 45 compact controls passing. The corrected
producer closes both exercised failure families:

* Compact selection consumes the same `payloadMapping` interpretation used by
  retained program readers. A candidate changing an ambiguous opaque reader's
  elected LOAD support falls back. The historical identity/cache success and
  actual-mutation rejection behavior are retained.
* Growing a mapped string pool checks clearance from the active PHT. A collision
  selects relocation rather than allowing the pool to overwrite that table.
  Both official cache-edit and SECTION-symbol composition scripts now pass.

The new 47 controls also exercise the PHT growth boundary and retained application
bytes. The compact BSS fixture checks actual native execution, zero-filled memory,
`AT_PHDR`/`dl_iterate_phdr`/disk PHT agreement, unchanged RELRO declarations,
cache idempotence/removal, both 4/64 KiB requested alignments and occupied-padding
fallback. These finite observations do not establish every loader or ELF
consumer's behavior.

## Source and replay scope

All 177 source-archive members were independently checked against the selected
Git tree. The owner used an established consistent 69 parent and forcibly removed
all artifacts for the complete 15 affected reverse modules before rebuilding;
each fresh job and warning-free successful link was checked. This is independent
inspection of the owner's affected rebuild, not an independent whole fresh build.
The source archive and build-log digests are preserved in the receipt.

The unchanged suites used test-corpus source `52c4f01` with the new executable;
`test_corpus_commit` and `executable_source` remain separate in the record.
Use the existing [portable replay instructions](../byte-equality-instance/README.md#replay)
and preparation/runner scripts with the selected executable. Repeat the later
augmented case59 from its recorded test revision separately. Some requests
contain their absolute fixture path, so changing that path changes the request.
Session logs under `/tmp` are evidence locations, not portable build inputs.

This record makes no timing inference, whole-concision claim, universal loader
claim or new useful-source construction theorem. The separately owned proposed
NixOS loader replay must retain its own source, consumer and producer bindings.
