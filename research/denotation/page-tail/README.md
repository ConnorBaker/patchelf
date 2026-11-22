# What an appended byte can change for a running ELF

A GNU-linked AArch64 program returns the byte of its one-byte object `sampled` as its exit status. The symbol is in an allocated NOBITS section at virtual address 0x400800. Its single LOAD starts at 0x400000, spans 136 bytes of file and declares 2,049 bytes of memory. The base file has 2,048 bytes. Appending one byte therefore changes no ELF header, program header, section header, instruction or symbol. [Program](probe.s) · [Linker script](layout.ld)

| LOAD permissions | Original | Append 53 at offset 2,048 | Append zero at 2,048 and 53 at 2,049 |
| --- | ---: | ---: | ---: |
| Read and execute | 0 | 53 | 0 |
| Read, write and execute | 0 | 0 | 0 |

Every entry is the native process exit status on AArch64 Linux 7.0.0-1025-nvidia with 4 KiB pages. The selected editor's ordinary structural validator accepted all six files. The permissions control changes only the LOAD flags. The neighbor control moves the nonzero byte by one. Run `python3 replay.py /path/to/patchelf.zst` with the selected native archive, or supply the selected executable directly. The script builds in a temporary directory and checks the editor hash. GNU binutils 2.42 generated the recorded files. [Replay](replay.py) · [Hashes and results](observed.json)

The gABI describes the memory following the file-backed extent as zero-filled up to the segment's memory size. Linux v7.0 maps file pages and tries to clear their tail, allowing a failed clear on a segment without write permission. This accounts for the permission distinction in the observed main executable. An enrolled observation of this program includes that load at 0x400800. A proof that appending preserves structural validation discharges only the structural part of such a contract. This fixture exercises native process startup on a constructed main executable. Ordinary relocation of a dynamic package and shared-library loading have separate execution paths. [ELF program loading §7.2](https://gabi.xinuos.com/elf/07-pheader.html#segment-types) · [Linux v7.0 ELF loader](https://github.com/torvalds/linux/blob/v7.0/fs/binfmt_elf.c#L388-L409)
