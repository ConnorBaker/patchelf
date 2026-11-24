# Version clearing and default library search

On AArch64 Linux with glibc 2.39, compact `e9b1ef486` (native `e6aa9b24`) passes 51 of 75 upstream Automake entries. Fourteen fail and ten skip. C++ `2b4b49d36` passes 65 with the same ten skips. Only `basic-flags.sh` changed verdict from the previous compact binary. It checks the presence of “patchelf” in output from version, help and empty argv. We also checked the exit code and the output streams of both help spellings and version directly. The public binary reports its own version. The seeded property suite passed all 25 generated cases on each editor. [Per-script results](../../../editor/tests/upstream-suite.json) · [Commands, streams, hashes and transcripts](receipt.json.gz) · [Upstream basic-flags test](https://github.com/NixOS/patchelf/blob/2b4b49d36b62690860414dd127f567be4f1f3208/tests/basic-flags.sh)

## What clearing changes for a package

A GNU-linked importer directly calls `vapi@V1` and the default `vapi@@V2`. The two implementations return 11 and 22. Reopening both files under their package names produces these outcomes on both tools. [Maintained package test](../../../editor/tests/package_options.py) · [Provider source](../../../editor/tests/rename.py)

| Cleared files | Calls from importer |
|---|---|
| Neither | 11, 22 |
| Provider only | 22, 22 |
| Importer only | 11, 11 |
| Both | 22, 22 |

Clearing both original provider ordinals makes each version halfword 1. All other original bytes are equal. `dlvsym(V1)` and `dlvsym(V2)` on the cleared provider both fail, ordinary `dlsym` returns the function giving 22, and its relocated function pointer calls 22. The tests also exercise `@file` for the symbol name. Clearing then renaming those same duplicate globals to `fresh_api` makes C++ select 11. Compact refuses the ambiguous rename before modifying the destination, in both flag orders. When clearing an absent original spelling on its own, compact retains the input's historical mtime. With an invalid second input, both commands leave the first file successfully edited. [Native readers](../../../editor/tests/rename_lookup.c) · [Clearing implementation](../../../editor/Editor/SymbolVersion.lean) · [Upstream clearing and ordinal update](https://github.com/NixOS/patchelf/blob/2b4b49d36b62690860414dd127f567be4f1f3208/src/patchelf.cc#L2809-L2834)

The importer also receives CLEAR and NODEFLIB in one invocation, in both argv orders. Its original provider remains available through its own RUNPATH. A normal invocation now exits 127 looking for libc. Supplying libc's directory restores execution, and the importer calls 11 twice, which distinguishes the cleared binding from its original 11/22. All four invocations of the editors produce these two process outcomes. Independent tests also measure version halfwords in all four class/endian layouts and a loaded one-byte object watching the assignment. [Compound package](../../../editor/tests/package_options.py) · [Foreign formats and overlapping object](../clear-version/README.md)

## Which library glibc finds

An unversioned client directly calls `zlibVersion` through `DT_NEEDED libz.so.1`. The ordinary process obtains a system version beginning `1.`. An explicit private directory supplies a second DSO with the same SONAME and a function returning `private-provider`. Every observation uses a fresh process with inherited `LD_*` variables removed. The explicit case adds only `LD_LIBRARY_PATH`. [Package and probe](../../../editor/tests/package_options.py) · [glibc search and cache filtering](https://github.com/bminor/glibc/blob/glibc-2.39/elf/dl-load.c#L2038-L2110)

| Original FLAGS_1 values | Upstream result | Compact result | Default-directory lookup on published result |
|---|---|---|---|
| Absent | Inserts 2048 | Inserts 2048 | Missing libz |
| 1 | 2049 | 2049 | Missing libz |
| 1, 0 | 2049, 0 | Refuses, destination intact | Upstream finds system libz |
| 1, 2048 | 2049, 2048 | 2049, 2048 | Missing libz |

All successful edits retain the private provider when the directory is supplied. An ordinary repeat preserves the file's mtime. The duplicate distinguishes the public producer's first-match rule from glibc's last effective occurrence. A theorem about setting a bit in the first occurrence alone cannot imply an effective default-directory ban. The file contract should identify both the encoded row and the search context for which it promises a change. [Compact word selection](../../../editor/Editor/Dynamic.lean) · [Upstream selection](https://github.com/NixOS/patchelf/blob/2b4b49d36b62690860414dd127f567be4f1f3208/src/patchelf.cc#L2214-L2255) · [glibc occurrence election](https://github.com/bminor/glibc/blob/glibc-2.39/elf/get-dynamic-info.h#L43-L69) · [Separate four-format checks](../../../editor/tests/nodeflib_formats.py)

The maintained suite ran 98 QEMU processes across i386, ARMhf, big-endian ARM and big-endian AArch64, and ten Nix `scanForReferences` queries on NAR bytes. Each of the sixteen official foreign originals also received a separate interpreter-only read/edit/read comparison on this binary. The older installed Nix/Conda interpreter and installed DEBUG supplements in the suite ledger retain their earlier source and binary bindings. The reproducible suite entry is `python3 -B editor/tests/comparison.py EDITOR --nix-scanner SCANNER`; the Nix driver named there prints each matching path's hash component. [Maintained entry](../../../editor/tests/comparison.py) · [Scanner source](../../../editor/README.md) · [Receipt](receipt.json.gz)
