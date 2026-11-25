# Which header byte does the program read after a first RUNPATH?

Five LLD-linked variants of upstream's AArch64 versioned executable call `exported_api` and read one byte from a linker-declared, size-one `STT_OBJECT` named `watched`. The C code and link command are identical. The assembly declaration gives the object a different absolute address in each link. The program prints the call result and byte, and returns 1 if the byte differs from the original value passed in argv. Each original returns 0. [Program](main.c) · [Link commands and native checks](replay.py) · [Source and output hashes](receipt.json)

| Enrolled address | Field in original owning LOAD header | File offset before → after | Actual byte before → after | Edited process exit |
| --- | --- | --- | --- | --- |
| 0x200128 | p_offset, low byte | 296 → 296 | 208 → 0 | 1 |
| 0x200140 | p_filesz, low byte | 320 → 320 | 200 → 152 | 1 |
| 0x200127 | p_flags, immediately before p_offset | 295 → 295 | 0 → 0 | 0 |
| 0x20012f | p_offset, high byte | 303 → 303 | 0 → 0 | 0 |
| 0x220128 | rounded LOAD alias of the first byte | 296 → 65,832 | 208 → 208 | 0 |

All 20 ordinary SET calls succeeded on preview `84afd1654`. In-place and explicit output, each with and without `--print-rpath`, delivered identical bytes on the same source. The printed operation reported the original empty path. A fresh command printed the complete 205-byte RUNPATH in every case. Every edited process still called the function returning 42. An independent Lean run reproduced the emitted file with `FirstRunpath.realize`, found each object in `Dynamic.memorySupport` on both files and used `Header.filePagesWith` to check the physical origins above at each of 4, 8, 16, 32 and 64 KiB. The processes ran on the host's 4 KiB pages. [Native and Lean checks](replay.py) · [Enrolled virtual reads](Read.lean)

In the tagged source, `CallbackSource.acquire` excludes readers overlapping the new prefix and tests the changed dynamic rows against original projected readers. It also changes fields in the original program headers. The row checks omit those assignments. The registered file theorem covers named and compiled path readers, loader array slots, the debugger slot and the requested versioned export. It has no conclusion preserving every `memorySupport` byte. These two executable failures delimit that guarantee. [Constructor and public dispatch](../../version-meaning/publication/distribution/release.patch) · [Tagged source-offer and publication proof, archived with distribution](../../version-meaning/publication/page-domain/README.md)

The alias and canonical examples demand different answers for the same original file offset. Testing every write against original projected offsets would reject the alias even though its virtual byte is supplied from the copied page. A preservation condition should compare the loaded value at the original object address under the independently elected mappings of each file. A matching byte at the old offset does not by itself establish that equation. The canonical header and rounded-page cases above give separate acceptance controls. [File origins and process receipts](receipt.json)

Run `python3 replay.py` in this directory on the recorded AArch64 host to reconstruct the packages, compile the tagged interpretation with the pinned SDK, run the installed tagged native and print the JSON receipt.
