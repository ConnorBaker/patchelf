# A relocated pointer reads the original interpreter suffix

An i386 PIE prints the C string reached through a genuinely relocated pointer, then exits with its length. The original string ending at the interpreter's first NUL is a live observation for this program. The changed cleanup preserves the first pointed-to byte. On previously working commands it clears later bytes that the program reads. All 20 normal editor commands in this experiment succeed and every public interpreter query and raw PT_INTERP read returns the requested path. [Guest](main.c) · [Command and independent readback](replay.py) · [Both binaries, original and emitted digests](result.json)

| Pointer position | Request | Original guest stdout / exit | Selected 19d131f2 | Masked a5b2f247 |
| --- | --- | --- | --- | --- |
| First interpreter byte | Grow and relocate | `/lib/ld-linux.so.2` / 18 | same / 18 | `/` / 1 |
| First interpreter byte | Shorten in place | `/lib/ld-linux.so.2` / 18 | `/ldshort` / 8 | `/ldshort` / 8 |
| Interior +8 | Shorten (chooses relocation) or grow | `linux.so.2` / 10 | same / 10 | `l` / 1 |
| Interior +16 | Shorten in place or grow | `.2` / 2 | same / 2 | `.` / 1 |
| Last character or original NUL | Both | `2` / 1 or empty / 0 | same | same |

Clang and LLD emit a freestanding ET_DYN main with a single R_386_RELATIVE in DT_REL. Each original changes only that relocation's implicit addend to the selected interpreter VA plus the indicated index. glibc 2.39 applies the relocation and the C program scans through NUL and calls the write and exit syscalls. Removing the relocation at +16 by changing its type to R_386_NONE and its DT_RELCOUNT to zero makes the otherwise identical guest fault with SIGSEGV. The edited images retain the original pointer addend. Their printed bytes change because the old backing at file offset 340 changes. Both long-path variants place the new PT_INTERP at offset 16,704. [Source and negative control](replay.py)

The existing relative-referent reader computes the full original suffix for pointers into DT_STRTAB. For other pointers it describes one byte. An actual C pointer does not carry an extent in an ELF relative relocation. In this case independent application code and guest executions establish what it reads. The narrower declaration explains why the masked editor can pass the file and memory tests that it performs. The earlier editor's contiguous cleanup incidentally retains the rest of the string after the first protected byte on the three positive cases; its in-place short edit at offset zero demonstrates the limit of that policy. [Relative referent](../../../../../../../editor/Editor/Dynamic.lean#L208-L215) · [Original resize](../../../../../../../editor/Editor/Interpreter.lean#L91-L125) · [Compared masked cleanup](../retire.patch)

A contract explicitly subscribing to the old interpreter string would acquire the suffix through its original terminator under the supported mapped views. Its protected read must constrain both the cleanup and the bytes written at the old site when electing an in-place replacement. If the new name conflicts, the constructor must use another placement or report the conflict. A one-byte subscription alone remains appropriate when the declared consumer only reads one byte. This experiment establishes the behavior of these guests, with both loader spellings resolving to the same i386 loader. [Cases and issued commands](result.json)

Run `python3 replay.py CLANG LLD QEMU_I386 I386_LD SELECTED MASKED`. The recorded toolchain used Clang/LLD 22.1.8, QEMU-i386 11.1.2 and Ubuntu's i386 glibc loader from libc6-i386-cross 2.39-0ubuntu8cross1. The executable needs no additional shared library. [Exact loader hash and results](result.json)
