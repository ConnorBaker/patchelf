# Combined ordinary path setters on ba409658

The complete AArch64 upstream suite passed 65 cases and skipped nine. All 79 runnable repository cases passed, with one linker-dependent skip. Each individual verdict on `ba409658e258ab1f15f7b4905f749b9c9407d891` agrees with eff4ee60. Compared with d8a8cf74, both affected case-59 scripts, raw path operands, version-path cleanup and upstream property-rewrite recovered. The property run passed 25 cases with six skips in 31 attempts. In a separate replay of the original failed case 26, the new writer set the exact path, printed it on reopen and ran with the fixture providers to print 42. [Complete suite](receipt.json.gz) · [Three revisions and upstream](controls.json.gz) · [Preserved input](../printed-runpath-d8a8cf74/README.md)

Across the 52 mixed-command comparisons, exit codes agreed with d8a8cf74 throughout. Eight differed in an emitted digest or diagnostic. Eighteen differed in some recorded field from eff4ee60. Four split-pool/name inputs retained their new setter success. The separately measured raw foreign print and ABI classifications and the native package run agreed. These host results bind to SHA-256 `ec3b20c9b6e1224d205935c98342490173e8c65a8ad0b12f235e431f9786add3`. [Commands and differences](controls.json.gz)

## Debug companions and actual runtime path data

GNU objcopy --only-keep-debug produces a debug companion with .dynamic and .dynstr of type SHT_NOBITS. On the original APT debug file and a freshly built AArch64 shared-library companion, C and eff4ee60 returned success and published the original bytes for --set-rpath B. Both d8a8cf74 and ba409658 refused with “unterminated runtime DYNAMIC” and preserved the existing destination. Upstream explicitly returns on the named .dynamic section type. [Source guard](https://github.com/NixOS/patchelf/blob/2b4b49d36b62690860414dd127f567be4f1f3208/src/patchelf.cc#L1812-L1817) · [Original observations](controls.json.gz)

Changing only the named section types on the intact library exposes the limits of that guard. Each input below called its native export for 42 and initially reported RUNPATH /original/lib through its loaded link map. The edit requested B.

| Original named section types | C and eff4ee60 | ba409658 |
|---|---|---|
| Original linker declarations | Successful write, loaded B | Successful write, loaded B |
| Only .dynamic changed to NOBITS | Successful identity, loaded /original/lib | Refused and preserved destination |
| Both .dynamic and .dynstr changed to NOBITS | Successful identity, loaded /original/lib | Successful write, loaded B |

The positive cases retain the actual program headers and mapped bytes. A separate trial reducing PT_DYNAMIC.p_filesz from 400 to zero on the intact shared library failed glibc dlopen before editing with “object file has no dynamic section.” The source thus supplies no positive runtime witness for that variation. Run the fixture generator in a fresh directory, use the existing loaded-path client on the originals and each successful output, and call answer through a freshly opened handle. The genuine answer.debug is the package-copy control. [Generator](debug-sources.py) · [Loaded path client](../runtime-path-stop/public-symbol-choice/mapped-paths/path.c) · [Exact observations](controls.json.gz)
