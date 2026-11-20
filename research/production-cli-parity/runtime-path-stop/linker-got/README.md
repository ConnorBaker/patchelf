# The AArch64 GOT word that designates DYNAMIC

Real GNU ld 2.42 emits different addresses for the PLT GOT and the symbol `_GLOBAL_OFFSET_TABLE_`. Their first words serve different roles. This distinction matters when advancing PT_DYNAMIC to remove a leading path while preserving other clients. The normal 878d0002 removal kept the original table address in these controls. The interventions below compare prospective table-moving implementations.

| GNU ld layout | DT_PLTGOT | Last JUMP_SLOT | Address designated by _GLOBAL_OFFSET_TABLE_ |
| --- | ---: | ---: | ---: |
| Default lazy | 0x1ffe8 | 0x20000 | 0x1ffe0 |
| Default now | 0x1ffd8 | 0x1fff0 | 0x1fff8 |
| Now with a linker-script literal | 0x1ffd0 | 0x1ffe8 | 0x1fff8 |

The Arm AArch64 System V ABI assigns DT_PLTGOT to the PLT-specific GOT and identifies the linker symbol with the first *regular* GOT entry. Its description of a regular GOT word holding the link-time dynamic address is conditional on the dynamic linker. Glibc before 2.35 used that address during its own bootstrap. This experiment uses explicitly registered code and data observations, independently of that historical use. [Arm AArch64 System V ABI, dynamic tags and GOT](https://github.com/ARM-software/abi-aa/blob/main/sysvabi64/sysvabi64.rst#global-offset-table-got)

GNU BFD defines the linker symbol when it creates the regular input GOT. At finalization it fills the regular header with the dynamic address and initializes three PLT GOT header words to zero. GNU ld's default script may merge the PLT input GOT before the regular input GOT into one output section named .got. The replay generates a linker map for each object. Its exact input contributions explain the 32-byte separation under default eager linking. The custom script is generated from the installed linker's own script and inserts one literal copy of the dynamic address between those two contributions. [BFD AArch64 symbol definition](https://github.com/RTEMS/sourceware-mirror-binutils-gdb/blob/binutils-2_42-branch/bfd/elfnn-aarch64.c#L7203-L7228), [BFD AArch64 header initialization](https://github.com/RTEMS/sourceware-mirror-binutils-gdb/blob/binutils-2_42-branch/bfd/elfnn-aarch64.c#L9321-L9354), [GNU ld output-section selection](https://github.com/RTEMS/sourceware-mirror-binutils-gdb/blob/binutils-2_42-branch/ld/scripttempl/elf.sc#L158-L165)

In a second build of each layout, one exported function reads the linker's regular GOT word using its resolved AArch64 ADRP/LDR instructions. Another reads an ordinary .data literal initialized to the same value. dlopen plus dlinfo identifies the actual dynamic table independently, and a call through a real PLT returns 73 from a separate provider. Each process runs with an explicit provider directory to hold library choice fixed during path removal.

After shifting the runtime and section declarations by one 16-byte row, only updating the designated word restored its relationship to the actual table while preserving the literal in all three layouts. Writing DT_PLTGOT[0] left the designated word stale everywhere. Writing the start of the named .got output worked on the default lazy input. Writing the word after the last JUMP_SLOT worked for the default eager input, changed the independent literal under lazy linking, and selected the linker-script literal under custom eager linking. Replacing all equal words changed the independent literal in every case. Every PLT call still returned 73, including the cases with stale or corrupted data.

**Source qualification.** For these unstripped inputs the defined local linker symbol, its recorded link map, and a separately decoded actual machine-code reference agree on the address. The original designated word equals the elected DYNAMIC address. After `strip --strip-all` the local symbols disappear, while the registered ADRP/LDR consumers and original linker's layout still identify both words. The replay re-elects both instructions from their exported symbols, decodes the two PC-relative addresses independently, and checks their values in a live process. A package can instead supply an authenticated original linker layout. A generic stripped merged output with only DT_PLTGOT, section name, and equal scalar values has insufficient evidence for this selection. Multiple successful witnesses are possible when a different representation retains each requested reader.

The six unstripped/stripped intervention inputs and their ordinary outputs were opened with both RTLD_LAZY and RTLD_NOW, plus six candidate layouts per input, for 96 fresh guest observations. The compact reference client links reproduce original file hashes 618b0e43 (lazy) and 1938dde7 (now). SHA-256 values and actual process results are in [result.json](result.json). To reproduce on AArch64 glibc Linux with GNU as/ld/strip and a C compiler, use a new working directory.

```sh
python3 replay.py --work "$NEW_DIRECTORY" --editor "$EDITOR_878D"
```
