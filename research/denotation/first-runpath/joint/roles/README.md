# Which installed provider answers the versioned call?

Both path roles ask the loader to search the same directory. Their priority differs. On this main executable with a direct dependency, DT_RPATH makes the requested directory precede the environment and DT_RUNPATH puts it after the environment. The running client identifies the chosen object by binding its existing `uncompress2@ZLIB_1.2.9` and `zlibVersion` calls, printing the version and decompressing the payload. A path printer returns exactly the same string for the two edits. [glibc lookup order](https://github.com/bminor/glibc/blob/04e750e75b73957cf1c791535a3f4319534a52fc/elf/dl-load.c#L1983-L2047) · [Upstream path-tag choice](https://github.com/NixOS/patchelf/blob/2b4b49d36b62690860414dd127f567be4f1f3208/src/patchelf.cc#L1959-L1969) · [File and binding results](result.json)

| After moving the whole installation | First RUNPATH | Forced first RPATH |
| --- | --- | --- |
| Environment names Ubuntu zlib 1.3 and the requested directory contains Nix zlib 1.3.2 | Ubuntu 1.3 | Nix 1.3.2 |
| Requested provider alone | Nix 1.3.2 | Nix 1.3.2 |
| Environment provider alone | Ubuntu 1.3 | Ubuntu 1.3 |
| Neither available | Loader exits 127 | Loader exits 127 |

Both upstream C++ and the Lean research command produced these bindings. The loader populated the original debugger operand with the active pointer for both Lean files. The upstream zlib outputs had different active operands. On the official LLD executable, the four public ADD/SET and print combinations produced identical bytes per role, with and without an explicit 65536-byte page request. The version definitions moved to 0x220760, the debugger used its original operand at 2230616, and the versioned export returned 42. The controls check old successful existing paths, 4096-byte page requests, no-clobber and an overlong name, including preservation of the prior destination on refusal. [Executed cases](check.py) · [Original layout and callback limits](../README.md) · [Page-option comparison](../argv/README.md)

The actual argv selects the requested tag once. The original writer receives it first. On refusal the same tag enters the joint writer's row assignment and its fresh named-observation check. The rule that frees a row by converting the legacy callback into an array element applies to either search order. The DEBUG row law applies to both tags, while the independently useful source-to-publication theorem for new successes remains open. The new command takes 4,289 linked Lean lines and the existing 120-line C++ adapter, equal to the earlier RUNPATH-only candidate. It still adds 104 linked Lean lines to the selected release. [Code differences](roles.patch) · [Frozen build](build.py) · [Native source counts](result.json) · [Debugger law](DebugTag.lean) · [Independent replay](retained.json)

Run `python3 -B research/denotation/first-runpath/joint/roles/check.py` from the research checkout. It rebuilds the frozen source with Lean 4.36.0-rc2 and uses a temporary directory for the linker fixtures, edited copies, provider withdrawals and C++ reference. An optional argument uses an existing native in its original Lake build tree.
