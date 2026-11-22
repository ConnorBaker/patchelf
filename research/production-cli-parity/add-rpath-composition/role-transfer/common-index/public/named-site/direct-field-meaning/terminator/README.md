# Which bytes terminate DYNAMIC?

The ELF64 terminator has an eight-byte tag followed by an eight-byte union. The generic ABI ends the dynamic array at the first `DT_NULL` and assigns no meaning to that entry’s union. Readability of every byte of the entry, and availability of one file offset for the entire entry, are stronger conditions. A relocated AArch64 library distinguishes all three. [Generic ABI, §8.3 and table 8.1](https://gabi.xinuos.com/elf/09-dynamic.html#dynamic-section) · [Pinned executable reader and original acquisition](../README.md).

The original GNU file has twelve live records. The first terminator occupies table offsets 192–207. Each test gives the second virtual page a different file origin and varies its declared LOAD permissions. All inputs have the same table contents. The native command is `8d616f014 --add-rpath x --output dest input`. The Lean columns use the original `activeRuntimeRows`, `pathNameSource` and the revised direct planner at `859bb1fe1`. The ten Linux-main and glibc-opened elections across five page sizes agreed for each case. The process column runs the physically moved library with glibc 2.39 on a 4 KiB AArch64 host. [Generator](../split_rows.py) · [Exact reader calls](Probe.lean) · [Per-file measurements](verified.json.gz).

| First byte on new page | New page flags | Lean active rows | Direct planner | Ordinary ADD | Relocated original’s provider |
| --- | --- | --- | --- | --- | --- |
| 184, last live record’s value | RW | 12 | refuses | refuses | 37 |
| 192, terminator tag | none | unreadable | refuses | refuses | SIGSEGV |
| 192 | W | unreadable | refuses | refuses | 37 |
| 192 | RW | 12 | accepts | writes | 37 |
| 200, terminator value | none or W | unreadable | refuses | refuses | 37 |
| 200 | RW | 12 | refuses | refuses | 37 |
| 208, first byte after terminator | none, W or RW | 12 | accepts | writes | 37 |

At offset 200 with RW backing, the actual reader assembles the terminal cell from two physical spans. Its tag starts at file offset 262136 and its mapped value at 393216. The old original planner asks for a single origin for the complete cell. One byte changed separately at offset 261984 from 65 to 54 gives the named, linked and mapped readers their own appended strings. Both dependency names survive. The moved client returns 37 and fails to load after its provider is withdrawn. Where the ordinary editor succeeds, it emits exactly the proposed bytes. All ordinary refusals preserve the existing destination. Its reported fallback diagnostic concerns string-pool ownership; the separate reader and planner calls expose the earlier failure. [SHA-bound commands, proposed files and reader results](verified.json.gz).

At offset 200 with no permissions, glibc still loads both the original and the proposed edit, while the current Lean reader requires the terminal value’s bytes to be accessible before it inspects the tag. At offset 192 with no permissions, the tag itself is inaccessible and the process segfaults. At offset 184 a nonterminal value spans the boundary. A terminal-only acquisition change must still account for this separate case. These results establish the invocation, page and permission contexts tested. The independent source proof and full-file admission are separate obligations. [Research source-to-file theorem](../../file-result/README.md).

Replay on AArch64 Linux with glibc using `python3 replay.py EDITOR LEAN DIRECT_MODULE_ROOT`. Supply the decompressed SHA-checked native from the [native receipt](../../normal-native-8d616f014/README.md), the Lean 4.29.1 executable and the flat compiled product import root of the [direct acquisition experiment](../README.md). The script verifies the fixture and native hashes, checks the complete case table and deletes its temporary packages. [Replay](replay.py).
