# External comparisons for the shared SHRINK interpretation

On AArch64 Linux, the source-defined directory and provider search in tree `3c51fe66f` builds native `8dd16ada`. Replaying the complete distribution patch in an independent Git index reproduced the editor subtree. A cold Lake build of the base editor with the two changed SearchPath modules reproduced the executable byte for byte. All four stock runs restored the same generated fixtures, verified all 105 checked-in test blobs and checked the installed binary after Automake finished. A pilot retained the borrowed binary’s timestamp and Automake relinked C++. The binary check caught that substitution. The recorded runs copied each executable with a fresh timestamp. [Full release receipt](8dd16ada.json.gz) · [Frozen distribution](../advancing.json) · [Replay patch](../advancing.patch)

| Profile | C++ pass / fail / skip | Lean pass / fail / skip |
| --- | --- | --- |
| Stock PATH | 65 / 0 / 10 | 63 / 2 / 10 |
| Stock PATH plus zsh 5.9 with completion | 66 / 0 / 9 | 64 / 2 / 9 |

All 74 script verdicts matched the corresponding c692 runs. Automake counts one script twice in its total of 75. The seeded run passed 25 and skipped eight. The maintained suite matched all 25 source digests, reported output and invocation counts, including 695 Lean commands, 457 C++ commands, 98 QEMU runs across four guest architectures and ten Nix NAR scans. [Stock and maintained drivers](../../../component-split/whole-suite/README.md) · [Previous source and package results](../../../../shared-path-inventory/no-clobber/owner-move/ordinary-command/first-add/publication/release-matrix/README.md)

The four auditwheel cases each gave identical intermediate and final bytes under both editors on the same original. All four moved packages returned 73 after withdrawing their original providers. Withdrawing their bundled providers then failed with the expected new SONAME. The three-editor auditwheel control exercised the actual version query. Conda-build created five archives. The ten offline installations reproduced the earlier results for path tags, provider withdrawal, and the command sequence for each package file. The two stock failures remain `invalid-elf.sh` and `shared-rpath.sh`. [Per-package commands, outputs and digests](8dd16ada.json.gz)
