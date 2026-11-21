# A previously readable byte changes in the running libzstd

The selected ordinary FORCE edit on Conda libzstd changes the already readable byte at load-base-relative address `0xf0069` from zero to `0x5f` (underscore). Each of two fresh processes loaded its own file with immediate binding and read the byte from memory. The region was `r-xp` at file offset `0xf0069` in both. Both processes called `ZSTD_versionNumber()` and received 10507. They also read the exported four-byte objects `g_debuglevel` at `0x11006c` and `g_ZSTD_threading_useless_symbol` at `0x110070`. Both remained zero at the same relative addresses. [Process maps, memory values and LOAD geometry](results.json) · [Selected f2c native and corpus bindings](../../../product-suite/factored-f2c1/README.md)

The original file determines the probe before the edit. Its RX PT_LOAD ends at `0xf0068`, where the mover proposes to put the pool. Reading the source's PT_DYNAMIC and following DT_STRTAB/DT_STRSZ finds the first nonzero pool character at index 1. The old file byte at RX end plus 1 is zero; the old pool character at index 1 is underscore. The f2c editor executes `--force-rpath --set-rpath '$ORIGIN/../lib'` on that original. The fresh output's own dynamic table locates the pool at `0xf0068`. The source hash starts `e7808cb1` and the complete edited file matches `7cb3bc1b` from the independently sealed cohort. Each process used `dladdr` on the version function to get its DSO base and identity, checked the path, device and inode against procfs, then read from the mapped address. [Replay](replay.py)

| Where the byte lies | Original | Edited |
| --- | --- | --- |
| Nominal RX memory/file extent | Outside, exclusive end `0xf0068` | Inside, exclusive end `0xf3b8c` |
| Real host's 4 KiB page-rounded RX mapping | Readable, one file-backed mapping | Readable, one file-backed mapping |
| 16 KiB rounded-LOAD calculation | One candidate at `0xf0069` | One candidate at `0xf0069` |
| 64 KiB rounded-LOAD calculation | Candidates at `0xf0069` and `0x100069` | Same two candidates |

The additional 64 KiB address comes from rounding down the RW LOAD's file offset and virtual address. At `0x100069` the actual 4 KiB processes each reported a `---p` reservation. The test never dereferences that address. The larger-page rows are calculations on the two program tables. Hardware page size in both recorded processes is 4096. [Native and modeled observations](results.json)

Equality of every previously readable byte would exclude this successful edit even when the enrolled consumers are those two object payloads and the version call. If a client enrolls the literal read at `0xf0069`, it observes a change and that retention request fails. A classification such as “outside the original segment's nominal extent” therefore gives insufficient evidence for disregarding every possible consumer. The experiment measures this byte and these consumers, and does not establish complete object-roster or loader equivalence. [Comparison with the mapped-object proof](../../object-support/README.md)

Run on AArch64 Linux with the original Conda DSO, Python 3.11+, procfs and the checksum-bound native or its zstd archive. The driver uses two fresh isolated Python processes. It automatically deletes its output and optional native extraction.

```sh
python3 -B replay.py --native F2C1_NATIVE_OR_ZST --report replay.json
```
