# Rejected compact-cache candidate69cfff8

The independently frozen producer `69cfff8cef54f136bc243fe68e998a1f1d9b3142`
(SHA-256 in the receipt) failed the unchanged historical corpus from52c4f01.
No test expectations or source scripts were edited for this replay.

| Corpus | Pass | Fail | Skip |
| --- | ---: | ---: | ---: |
| Official upstream scripts |62|2|9|
| Historical repository scripts |73|1|1|
| Separately augmented cache case59 |45 controls|0|0|

Official `build-resolution-cache-edits` and `build-resolution-cache-symtab`
failed during path mutation after cache creation with `emitted ELF extends past
its file-backed data`. Historical `59-program-path-bytes` failed the cache plus
same-path identity request with `retained program LOAD mapping changed`. Its
intentionally ambiguous NOTE/LOAD observation had previously been accepted for
identity operations; subsequent actual mutations were still required to fail.
Passing the new compact BSS controls does not erase these regressions.
The property test retained25 passes/zero failures/six skips in31 attempts.

The executable was built from the actual selected source: all177 archived files
were checked against Git, and all ten mandatory source-reverse modules were
freshly built from a never-trial copy of the consistent52c parent. This is an
independent inspection of the owner's rebuild, not an independent whole build.
The exact same official fixture path, original file hashes, tools, explicit
hello/coreutils/emulator inputs and seed were reused. The machine record clearly
separates executable source69cfff8 from unchanged test-corpus source52c4f01.

`receipt.json` preserves all case/script/fixture bindings, result differences,
augmented-test bindings and hashes of session failure copies. The two failed
official scratch trees were copied before another replay could replace them.
The program-observer TemporaryDirectory cleaned its input after failure; its
unchanged source generator and error are preserved, without claiming recovery
of the original input. The copied outputs are session evidence; portable replay
uses the existing preparation and suite runners described in
[the preceding verification](../byte-equality-instance/README.md).
No timing, universal ELF validity or loader-equivalence claim is made.
