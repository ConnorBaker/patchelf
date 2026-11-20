# One interval, two program readers, and GNU strip

An AArch64 executable has a 68-byte PT_NOTE group. A second program header of OS-specific type 0x600000fb designates the final 32 bytes at file offset and virtual address 632. The source guest also reads its own bytes at offset 3612. The edit changes its search path to the recorded 205-byte spelling. The application read, the two program views, and the behavior of the stripped executable distinguish placements that all publish the requested path. [Exact native suite](../../../whole-6e384fd4/README.md) · [Replay](opaque_roles.py) · [Measured headers, outputs and statuses](opaque-roles.json)

| File construction | Guest | Guest after strip | Opaque payload before / after strip | Ordered NOTE bytes after strip |
| --- | ---: | ---: | --- | --- |
| Original | 0 | 3 | equal / equal | equal |
| Actual public 6e384fd4 | 0 | SIGSEGV | equal / equal | equal |
| Actual upstream 2b4b49d | 0 | 3 | changed / empty | equal, split across two headers |
| Move both program readers | 0 | 3 | equal / equal at a new address | equal |
| Keep the opaque header, leave 32 zero bytes | 0 | 3 | changed / empty | equal |
| Keep the opaque header and restore its source bytes | 0 | 3 | equal / empty | equal |
| Also bind the existing ABI-note section to the old interval | 0 | 3 | equal / equal | shortened to 36 bytes |
| Give the old interval an additional unnamed allocated PROGBITS section | 0 | 3 | equal / equal | equal |

Status 3 means that the guest started and reported the missing marker, as it does on the stripped original. The last five constructions are diagnostic edits to the actual native result for the corresponding nested-NOTE source. The public chooser does not implement them. The additional-section control keeps the complete original opaque header and all 32 bytes across strip. It adds an observable section. Retargeting changes the original address. Neither control establishes the meaning of an unknown consumer or justifies either change for every ELF. Concatenated NOTE equality allows the upstream split; the report also records the individual extents, flags and whole-header equality. [Observations](opaque-roles.json)

The source with SHA-256 0741fb7c… is the start-marker fixture with the second header constructed by [second_note.py](../second_note.py) and its type changed from PT_NOTE to 0x600000fb. Pass this original, the frozen 6e executable, the frozen upstream executable, GNU strip and a new work directory to the replay. It checks the first three hashes, generates its own edited inputs and checks all eight pairs.

### What the running process reads

A preload constructor uses AT_PHDR to identify the main image and follows its live DT_STRTAB. It reads the mapping permissions from Linux procfs and all eight bytes at the original BSS address. The original pool was r-xp. The additional-section layout yields r--p. Extending the writable LOAD places the pool in rw-p memory. Extending the original RX LOAD and shifting the writable segment's file offset keeps it r-xp. All four report eight zero BSS bytes and reach the guest before and after strip. These are actual host observations; the constructor alone does not prove applicability on a different loader or page size. [Constructor](pool_permissions.c) · [Exact files, permissions and guest readings](pool-observations.json)

Counting literal obsolete path bytes reveals another difference on this source. The additional-section output removes the original occurrence. The first writable-tail trial keeps one occurrence. The first RX-extension trial leaves two, including one in the copied pool. Neither output satisfies obsolete-text elimination for this example. The application marker and dynamic path can both read back correctly while these bytes remain. A general cleanup must account for live suffix aliases. [Source and post-strip counts](pool-observations.json)

Both segment-extension constructors now eliminate the obsolete spelling on the original, publish the complete requested path, and reproduce the native BSS and guest findings before and after GNU strip. The two corrected outputs are 71,296 bytes (writable tail) and 136,336 bytes (RX extension). The original is 70,800 bytes. A separate weak-symbol lookup that shares the old spelling or its suffix distinguishes dead bytes from live data. [Independent cleaned outputs](clean-pools.json) · [Writable-tail constructor](../writable-tail/README.md) · [RX extension and live aliases](../readonly-shift/README.md)

### An incompatible pair of requested observations

Linux computes the file start for a segment mapping by subtracting the virtual address's offset within its page. Under the 64 KiB mapping model on this source, the four bytes at relative VA 66,939 in the writable LOAD's page prefix read file offset 1,403, the original literal `/old`. After the RX extension those same four addresses read file offset 66,939. The clean output has four zeros there. Reinstating the four bytes makes the modeled read agree and puts one literal occurrence back into the file. The 4 KiB host guest still finds its application marker. This particular 64 KiB observation was computed from the actual program headers. [Linux elf_map](https://codebrowser.dev/linux/linux/fs/binfmt_elf.c.html#375) · [Executable control and exact numbers](prefix-backing.json) · [Replay](prefix_backing.py)

For any pair of file-backed windows, the same conflict follows from Lean's list infix relation. If an observed source window contains the spelling and the output file contains no occurrence, every output window differs from the source window. That includes a window at a newly chosen offset. The theorem reuses the existing proof for actual ByteArray slices. It applies when a caller elects a contiguous file-backed read and requires global erasure. It does not assert that every loader or application elects these bytes. [Kernel-checked theorem](RetainedBacking.lean)
