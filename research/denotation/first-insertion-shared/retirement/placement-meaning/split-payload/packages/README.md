# A long first path on a relocated zlib consumer

The split placement published a working 8,192-byte RUNPATH and RPATH on an AArch64 LLD executable that decompresses data through `uncompress2@ZLIB_1.2.9`. Each absent directory component was shorter than 64 bytes and relative to the executable. The last component was `$ORIGIN/../lib`. The package’s original lacked a path and exited 127 without a supplied provider. On this original, preview `b929868c` accepted 2,099 and 2,788 bytes, then refused 2,789 and 8,192. Split `5258de2c` accepted all four lengths. On each successful request the combined print emitted the original empty line, the subsequent print returned the entire new operand, and quiet and printing requests emitted identical files. Each tested refusal preserved an existing output. [Command and process replay](replay.py) · [Inputs, outputs, and binding observations](result.json.gz) · [Original package fixture](../../../version-meaning/replacement/roles/pages.py)

| Installed providers after moving the package | RUNPATH | Forced RPATH |
| --- | --- | --- |
| Private Nix zlib alone | 1.3.2 | 1.3.2 |
| Private zlib and Ubuntu zlib on `LD_LIBRARY_PATH` | 1.3 | 1.3.2 |
| Ubuntu provider alone on `LD_LIBRARY_PATH` | 1.3 | 1.3 |
| Both withdrawn from the process search path | Loader exit 127 | Loader exit 127 |
| Private provider restored, ordinary environment | 1.3.2 | 1.3.2 |

Each successful process decompressed the original payload. glibc’s binding records identify the exact installed files supplying both the versioned function and `zlibVersion`. This matrix ran on every published package file. Even the 205-byte request produced a 331,304-byte file under split compared with 69,160 bytes under the preview. [Per-file relocation, competing-provider and withdrawal results](result.json.gz)

## Which header values survive?

The running application, the edited file and the dynamic loader can subscribe to different header values. The active PHT agreed byte-for-byte through Linux `AT_PHDR`, glibc `dl_iterate_phdr` and the reopened executable on every successful package and header test. Reducing the declared PT_PHDR memory size by one made that same check exit 101. Seven small executables separately read a byte whose virtual address is a hidden absolute symbol. Each checks its original value while running on its own emitted file. [Active PHT checker from the maintained suite](../../../../../../../editor/tests/program_headers.py) · [Fixed-address guest source](../../header-reader/main.c) · [Actual program exits](result.json.gz)

| Subscriber | Original byte | Preview, 205 bytes | Split, 205 or 8,192 bytes |
| --- | ---: | ---: | ---: |
| Low byte of `e_phoff`, VA 0x200020 | 64 | 64 | 64 |
| Third byte of `e_phoff`, VA 0x200022 | 0 | 0 | 4 |
| Low byte of `e_phnum`, VA 0x200038 | 11 | 11 | 12 |
| High byte of `e_phnum`, VA 0x200039 | 0 | 0 | 0 |
| Original writable LOAD’s offset byte, VA 0x200128 | 208 | 0 | 208 |
| Neighbor, VA 0x200127 | 0 | 0 | 0 |
| Second mapping, VA 0x220128 | 208 | 208 | 208 |

The split file for the low `e_phoff` subscriber placed the active table at 262,208 and retained the observed byte 64. The third-byte subscriber’s file placed it at 262,144 and the guest exited 1. The guest reading the row count also exited 1. At 205 bytes the preview kept both of those observations while losing the original LOAD-offset byte. Placing the old success first would retain its emitted file for that request. At 8,192 bytes, promising any of these original header readings requires checking the particular subscribed value on the placement the command publishes. [Command, file and actual process observations](result.json.gz)
