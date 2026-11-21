# Electing the original DYNAMIC dependency names on a stripped i386 executable

LLVM 21.1.8 `llvm-strip --strip-all` removes the local hidden `_DYNAMIC` symbol and its static symbol table. The 303 bytes of executable `.text` remain identical, SHA256 `c452bf562113f39600d671afda1920762c312bc5ec05bea0cb9e828e950d09cd`. The instruction at 0x08001491 still loads 0x080025b0 into EDX. Both source programs print `libc.so.6` through that literal and through PT_DYNAMIC. The dynamic symbol table contains seven entries and has no `_DYNAMIC` symbol in either original. `--strip-debug` retains the local symbol, while `--strip-unneeded` also removes it. These options are separate controls in guest.json.

The normal 11d85f865f81cc7cbb2b3377513b25ba5449b25e command `--add-needed libfoo.so --output dest source` returns zero and writes the exact bytes computed by its original-source public qualifier on both inputs. The ordered linked and loaded source extents agree at 0x080025b0 for 168 bytes. The following guest readings use each table's own DT_STRTAB and ordered DT_NEEDED rows.

| Source | Source bytes | Output bytes | Old-VA names after ADD | PT_DYNAMIC names after ADD |
|---|---:|---:|---|---|
| Original LLD ET_EXEC | 3,784 | 4,088 | libc.so.6 | libfoo.so, libc.so.6 |
| llvm-strip --strip-all | 2,812 | 3,116 | libc.so.6 | libfoo.so, libc.so.6 |

On the stripped file the compact and sparse layout candidates both succeed, returning 3,116 and 5,724 bytes respectively. The normal command selects compact. Eager and lazy guest runs agree. Withdrawing libfoo.so or its libbar.so dependency prevents startup of both edited files, confirming actual loader use of the new dependency. Guest commands on the four original controls continue to work under withdrawal. The stripped input and normal emitted file have SHA256 `30b16d25f1b1dad852a184da098def8136f19fdc26eb0c5b11370d5533237995` and `3cc18b4cadd42a520f3687f69d83f7de87b7ea5f85d462bb4fc465eacb64d1a3`.

Geometry.lean demonstrates a symbol-independent enrollment using the original actual i386 little-endian Linux ET_EXEC view, named DYNAMIC extent, ordered LOAD pages, all program-role origins, and agreement of independently read linked/mapped NEEDED names. The same source VA and extent then identify the output observation, even when the newly elected PT_DYNAMIC is elsewhere. A live metadata symbol was an extra restriction in the proposed enrollment. This experiment establishes an actual fixed-address client on the two sources. The proposed source observation is meaningful for the stated class of files whether an individual program contains such a client. Retaining names covers neither pointer identity, all other tags nor the complete array. The sparse-rotation sibling packet demonstrates the distinctions.

## Replay

Run `python3 replay.py GIT_REPOSITORY SDK_BIN USEFULADD_TIER MAIN_TIER LLVM_STRIP GUEST_RECOVER_PY`. The runner verifies both original 11d source/facet manifests from 3cf37ccc641f752920a0758f8f328822f0408910 and uses the existing Lean 4.29.1 binary. The two tiers can be the same merged directory. Source client and providers come from the dynamic-anchor parent and the LLD archive at 3cdde85c4. Pass the literal llvm-strip entry point, whose digest is pinned in the runner. LLVM's shared executable dispatches on argv[0], so invoking its resolved llvm-objcopy basename selects another interface. Guest recovery uses the previously retained suite-native-parents-20261120/recover.py for qemu-i386-static, ld-linux.so.2 and libc.so.6. The runner uses a fresh temporary directory for both editor outputs.

The comparison at 11d is frozen. A subsequent writer may realize the fixed-VA names in another way. The test's original symbol-independent machine-code evidence and reopened table readings remain independently applicable.
