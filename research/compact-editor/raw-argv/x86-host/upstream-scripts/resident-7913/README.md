# A second RPATH edit after GNU strip

The installed x86-64 Nix patchelf 0.19.2 still runs after a first RPATH change and GNU strip. The second change with Lean native `7913bdc4` refuses before emitting bytes. It reads the source names and assigns their new values, then seeks the program-header table at the first LOAD's virtual address plus the new file offset. GNU strip preserved the 784-byte table's virtual address. [Package inputs and phase results](results.json.gz) · [Lean probe](Stage.lean)

| First allocation page size | Stripped file offset | Address inferred by editor | Address in PT_PHDR and its readable LOAD |
|---:|---:|---:|---:|
| 8,192 | 0x4a000 | 0x44a000 | 0x45e000 |
| 65,536 | 0x50000 | 0x450000 | 0x460000 |

Linux 6.12 selects the last LOAD covering the first file byte of the main executable's table. The consumer still needs access to every header it reads. At startup glibc uses the supplied table and can use PT_PHDR to compute load bias. For a library opened later glibc can select a rounded mapping or copy the table. The recorded Nix processes ran under QEMU user mode with their packaged glibc. [Linux selection](https://github.com/torvalds/linux/blob/adc218676eef25575469234709c2d87185ca223a/fs/binfmt_elf.c#L1184-L1192) · [glibc main program](https://github.com/bminor/glibc/blob/ef321e23c20eebc6d6fb4044425c00e6df27b05f/elf/rtld.c#L1142-L1155) · [glibc shared mappings](https://github.com/bminor/glibc/blob/ef321e23c20eebc6d6fb4044425c00e6df27b05f/elf/dl-load.h#L87-L97) · [glibc copy fallback](https://github.com/bminor/glibc/blob/ef321e23c20eebc6d6fb4044425c00e6df27b05f/elf/dl-load.c#L1288-L1307)

Upstream and research native `cad1dbcc` completed the second edit at both sizes. Each resulting x86-64 patchelf edited a Nix xz. After moving xz and its library it selected the moved liblzma, compressed and decompressed the same payload, and exited 127 when the library was withdrawn. Across the six earlier successful Lean second edits this candidate emitted the same bytes as its predecessor. [Package comparison](package.py) · [Ordinary change](../strip-packages/active-pht/active.patch) · [Live plan](../../../../../current-plan.json)
