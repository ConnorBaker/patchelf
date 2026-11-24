# What the shared RUNPATH test counts

The first long SET succeeds on both editors. Each prints the requested path, exports `a_symbol_name` through `nm -D`, and produces zero `strings` lines containing eight consecutive Xs. The next assertion is the first failure. GNU `strings | grep -c a_symbol_name` includes occurrences outside every current section. It counts four lines in the compact output and three in the original. The input uses DT_RPATH, and the public SET selects DT_RUNPATH. [Upstream shell test](../../../tests/shared-rpath.sh) · [Fixture source](../../../tests/shared-rpath.c) · [Fixture link options](../../../tests/Makefile.am) · [Replay](replay.py)

The replay regenerated the 70,440-byte official AArch64 input with its recorded SHA-256 `bfb2742116f67b71ee1ecbbcd1af9902220736dc4584e39096ed37125a330e13`. It ran the original shell script, then continued each of its three edits independently of the failed assertion. Each cell gives the number of symbol-name lines followed by the number of eight-X lines. [Suite receipt and input hash](../../../editor/tests/upstream-suite.json) · [Replay](replay.py)

| Public edit | Compact e6aa9b24 | C++ ordinary | C++ no-sort | C++ no-clobber-old-sections | C++ both flags |
|---|---|---|---|---|---|
| Original → long | 4 / 0 | 3 / 0 | 3 / 0 | 4 / 0 | 4 / 0 |
| Original → short | 4 / 0 | 3 / 0 | 3 / 0 | 4 / 0 | 4 / 0 |
| Long → longer | 4 / 1 | 3 / 1 | 3 / 1 | 5 / 2 | 5 / 2 |

The original name starts at file offsets 0x349 in .dynstr, 0x1017d in .debug_str and 0x10a31 in .strtab. After the compact long SET, 0x349 still lies in a readable mapping outside any current section. The newly selected .dynstr spells the symbol again at 0x6d1. The two other sections retain it. C++ overwrites the old replaced section with Z bytes by default. Separately, its pathname writer checks which references share the terminating NUL before filling an old path with Xs. The no-sort flag changes header sorting, and both count columns stayed fixed when it was toggled. The no-clobber flag accounts for the first extra copy. The last row distinguishes that C++ mode from the compact editor. [C++ section replacement and path sharing](../../../src/patchelf.cc) · [Compact retirement and placement](../../../editor/Editor/Dynamic.lean)

## Two readers of the original address

A matched input re-elects the exported object `a_symbol_name` at its own original name bytes using a valid .dynstr section index and size 14. Native glibc `dlsym` reads the original 13 characters and NUL before editing and after the compact long SET. Ordinary C++ changes all 14 bytes to Z. Its no-clobber mode preserves the full value. A second library has a normally linked AArch64 function that returns the original address via PC-relative instructions. GNU ld resolves it at link time. Removing the linker-only symbol leaves no registered symbol or dynamic relocation for that private address. The full 14-byte process reading has the same three outcomes. The compact implementation enrolls sized defined objects and selected relocation referents. That gives no completeness result for arbitrary instructions reading further addresses. [Native consumers and build](replay.py) · [Compact memory support](../../../editor/Editor/Dynamic.lean)

For an inventory-aware candidate, separate the meaning at the active pool from observations of the old origin. `retire` currently builds one assignment using both pool references and independent storage readers. `windows` and `StoredPaths` require that assignment at both origins. In this example the symbol's st_name follows the relocated DT_STRTAB. Leaving the old spelling there again is a consequence of the stronger storage equation. Replacing it with active-name readback and permission for each actual old-origin observation could retire the duplicated equality. Treating the vacancy as permission to clear the old spelling breaks the PC-relative test. [Storage theorem and checked writer](../../../editor/Editor/Dynamic.lean) · [Independent process control](replay.py)

A sufficient domain for changing previously mapped bytes needs a closed description of the readers promised by the operation, or a layout that supplies the original value at each retained address without a second on-disk spelling. Absence of an ELF symbol or relocation operand is insufficient for the first condition. A fitting, unoccupied span in the active pool would avoid this move. The official input has none for either new path. All 103 pool bytes occur in dynamic symbol readings, the preceding .dynsym ends exactly at the pool start, only one padding byte precedes the following .rela.dyn, and even the shorter spelling needs ten bytes including NUL. No whole-editor reduction or alternative layout satisfying both readings for this exact input has been demonstrated. [Input and output replay](replay.py) · [Allocator bounds](../../../editor/Editor/Dynamic.lean)

Run on Linux AArch64 with GCC, GNU binutils and Python. The measured comparison used upstream source `2b4b49d36`, C++ binary `48efde6a0b19fe6d6f371f770f2a67323b5c656fdb0cc93ea1217b3903ab4261` and compact binary `e6aa9b24a1b21d396cf3498bc4b7b0c8843bcb9d383b90574c1b74e01fcae0d5`. `--original` accepts the upstream suite's linked fixture directly. [Replay](replay.py)

```sh
python3 replay.py /path/to/pinned-upstream/patchelf /path/to/compact/patchelf
```
