# A dependency edit changes when libz finalizes

On the installed AArch64 libz 1.3, both the selected Lean editor and the d111 research editor can add the requested provider and keep the public CRC result yet suppress a DSO termination callback at unload. Upstream master and research candidate 7558cd19 preserve the callback. The probe registers its own callback with the library’s relocated DSO handle. This establishes which finalization behavior changed. Whether zlib itself registers a callback is a separate question. [Exact files, guard bytes and dependency order](results.json) · [Native probe](unload.c) · [DSO destructor runtime API, §3.3.6.3](https://itanium-cxx-abi.github.io/cxx-abi/abi.html#dso-dtor-runtime-api)

| Library passed to a fresh glibc process | Guard byte on load | Callback count immediately after dlclose |
|---|---:|---:|
| Installed original, SHA-256 starting 52a1d5c0 | 00 | 1 |
| Upstream native 2b4b49d3, after ADD | 00 | 1 |
| Selected native runtime 92d3438f or d111 research native, after ADD | 39 | 0 |
| Same d111 file with only bit 0 of that byte flipped | 38 | 1 |
| Same file with only bit 1 flipped | 3b | 0 |
| Same file with only bit 0 of the following byte flipped | 39 | 0 |
| Same file with all eight original BSS bytes restored | 00 | 1 |
| Ordinary research Main at 7558cd19, output SHA-256 starting 0ca5f938 | 00 | 1 |

All twelve cases returned version 1.3 and CRC-32 cbf43926 for the nine bytes of 123456789. Both native Lean editors reproduced the change when adding a package-local DSO and when adding a second libc.so.6 occurrence. Upstream preserved the callback in both. Each run verifies the actual NEEDED order, FINI_ARRAY and relevant relocations, the 76 unchanged code bytes, the live relocated DSO handle, and the eight guard bytes before closing the handle. The probe flushes and calls _exit after reporting the count, isolating finalization at dlclose from finalization at process exit. [Independent replay](replay.py) · [Observed outputs](results.json)

The finalizer for this binary is reached through the relocation at 0x2fc60. At 0x21a4 it loads a byte from VA 0x300a0, branches on its low bit at 0x21a8, and calls __cxa_finalize with the handle from 0x30098 if the bit is clear and the function is present. The original eight bytes are at the start of writable zero-fill. In the d111 result the enlarged LOAD maps file offset 131232 to this address. The bytes there spell 91605569. The one-bit counterfactual isolates the difference this finalizer observes. Other consumers may read the remaining bytes. [Installed memory reads](../installed.json) · [ELF program headers](https://gabi.xinuos.com/elf/07-pheader.html)

The same file offset lies at the start of the active .gnu_debuglink section in the compact result. The genuine Ubuntu debug object for this build has SHA-256 f89b86f192fdd48f5d7fc7c852599aa1715f6b79bf78250168b005b163ba59f8 and CRC-32 230bff6a. With that object alongside each test file, offline GDB resolves zlibVersion to zutil.c line 28 on the original, upstream, selected, d111 and 7558 outputs. All four bit/zero controls lose that lookup. The probe checks that GDB attached the separate debug object and disables debuginfod and build-ID lookup directories during the read. Pass the downloaded object via --debuginfo to reproduce the debugger results. [Official Ubuntu debug object](https://debuginfod.ubuntu.com/buildid/299160556995b447230c1130e64ae287b1eec3b6/debuginfo) · [GDB debuglink lookup](https://sourceware.org/gdb/current/onlinedocs/gdb.html/Separate-Debug-Files.html) · [Per-file debugger and unload observations](results.json)

On this compact layout the unchanged finalizer requires an even first byte, while the debugger's original basename requires ASCII 9 (hex 39), an odd byte. Holding the code, the file-backed origin and this debugger search context fixed makes those requirements incompatible. The candidate preserves both by using different backing. A conforming construction need not make every inactive file byte equal to the source.

The design consequence is to interpret the initialized memory of the original writable LOAD and of the result. A writer may move the added metadata or satisfy compatible destination reads by assigning zero bytes. Any live section sharing the new backing has its own requirements. The eight-zero diagnostic and the passing research output have different file hashes. A useful-source theorem for ordinary ADD still needs a rule for finding a layout that meets all enrolled observations. [Pointwise compatibility proof](../fibers/README.md) · [Original-layout resources and file construction](../interval-repair/README.md)

Run on AArch64 Linux with a 4 KiB host page and the hash-pinned libz. Supply the native archive directory, upstream executable and original libz as positional arguments to replay.py. The optional --candidate argument accepts the actual output of 7558cd19 for the package-relative request. The native comparator cases and bit controls are regenerated from the original on each run. [Replay](replay.py)

## Does the failing observation depend on which string was edited?

With the same installed libz, long operand, provider, loader and debugger, all twelve native edits produced the requested dynamic entry, returned zlib 1.3, computed CRC-32 cbf43926 and resolved zlibVersion to zutil.c:28. The selected Lean executable suppressed the registered unload callback after each of ADD, SONAME, RPATH and RUNPATH. Upstream master and candidate e3ba invoked the callback on all four. The callback count and debugger lookup come from the same output file in each case. A separate Conda libz 1.3.2 experiment also traces the real finalizer without registering a test callback. [Twelve native outcomes](native-family.json) · [Replay with authenticated Ubuntu debug symbols](native-family.py) · [Conda FORCE-RPATH](conda-force/README.md).
