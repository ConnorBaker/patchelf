# The main relocation table can initialize a different function pointer

A dynamically linked AArch64 PIE has one counted R_AARCH64_RELATIVE relocation. PT_DYNAMIC selects an allocated PROGBITS table at 0x2a0. Its row initializes a callback to the function returning 88. The conventional section named .rela.dyn sits at 0x260; its row chooses a function returning 35. Both tables are mapped and well formed. The assembly then calls the relocated pointer and returns its result as the process status. The matched control puts the same row in the two distinct tables. [Assembly](start.s) · [Fixture, independent PT_DYNAMIC/LOAD interpretation and actual calls](replay.py)

| Native AArch64, distinct callbacks | Source | Same path | Short change | 6,001-byte change | Remove |
|---|---:|---:|---:|---:|---:|
| Production edf21a1 | 88 | 88 | 88 | **35** | 88 |
| PLT-only correction 4816212 | 88 | 88 | 88 | **35** | 88 |
| Generalized runtime-role correction b880a09 | 88 | 88 | 88 | **88** | 88 |
| Upstream C 2b4b49d | 88 | 88 | 88 | **35** | 88 |

All four commands in each row edit successfully. For the three affected tools, growth redirects DT_RELA from the alternative to the conventionally named table and changes the signed addend. The equal-table control also redirects the pointer on those tools, yet still executes the intended function. This distinguishes selection of an address from interpretation of the records reached there. The generalization follows the source association when a section moves and compares the records selected on both files. The independent writer/reader run used immutable edf, b880 and C binaries. The PLT-only binary path was reused by its owner after the initial eight executions; its recorded outputs were hashed, re-read and executed independently. [24 native command results](aarch64.json) · [Preserved eight PLT-only outputs](plt-only.json)

A second PIE uses i386 DT_REL and one R_386_RELATIVE. The selected row contains an address to be relocated; the addend comes from the existing word at that address. Changing the selected table changes which of two callback slots receives the load bias. The unchanged test program calls the relocated callback and returns 35 or 88. Under qemu-i386 and its real guest glibc, b880 preserves both answers for same-path, short-path and removal operations. Its foreign-class path command refuses both long edits before altering an existing destination. Upstream C succeeds on both long edits and redirects the distinct source from 88 to 35. The two 32-bit source tables use identical relocation types and word sizes. [Assembly](start32.s) · [Reproduction](rel32.py) · [16 real guest command results](i386.json)

The current observation includes class and byte order, role, REL/RELA format, optional stride and relative count, and complete ordered row bytes. It does not by itself retain implicit REL addend words at relocation sites, symbol binding, loader phase, code under the target address or effective memory mappings after page overlays. This experiment separately exercised the native callback and observed site values. It supports keeping role election and transport shared across PLT and main tables, with explicit consumers for any stronger effect. [AArch64 dynamic relocations](https://github.com/ARM-software/abi-aa/blob/2025Q1/aaelf64/aaelf64.rst) · [glibc counted and remaining relocation processing](https://github.com/bminor/glibc/blob/glibc-2.39/elf/do-rel.h#L94-L129)

## Reproduction

Use AArch64 Linux with a native assembler/linker, cc, readelf and the installed AArch64 loader. Supply the pinned Lean and C executables and an existing scratch directory. The guest replay takes the GNU i686 cross assembler and linker, their host library directory, qemu-i386 and a matching guest prefix containing lib/ld-linux.so.2.

```sh
python3 replay.py --out "$OUT" --tool edf "$EDF" redirect --tool fixed "$B880" preserve --tool upstream "$UPSTREAM" redirect
python3 rel32.py --out "$OUT" --as "$AS32" --ld "$LD32" --host-tools-libs "$HOST_LIBS" --guest-prefix "$GUEST" --qemu "$QEMU" --fixed "$B880" --upstream "$UPSTREAM"
```
