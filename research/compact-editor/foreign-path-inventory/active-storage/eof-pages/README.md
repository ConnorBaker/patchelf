# Which old reads survive growth to EOF?

The unshifted PowerPC realization preserves the location, length and contents of the PT_PHDR *descriptor*. Its active program table still changes. A package reading the first LOAD's size and the loader's DEBUG byte changed stdout from hex `0040` to `c240` in both lazy and eager binding. A subscriber one address later retained `0040`. These runs use separate PPC package sources. The following measurements use the stock file before runtime relocations. [Construction](../terminal_eof.py) · [Package executions](../terminal-eof.json)

The original stock file ends at offset 7746. At VA `0x10001e42` the enlarged R-X LOAD supplies the first interpreter byte, 47. In the 4 KiB world that address had no LOAD mapping. In each larger compatible world it already read zero from the original file's partial final page. Existing R-X/W aliases also expose changed fields. The table counts **virtual byte addresses**, including aliases, across all pages elected by the last original LOAD at each address. Ordinary preserved access means equal values at every old readable VA. Each of the six accepted fixtures refutes that specification in every world. Alpha and PPC PIE fail the construction's geometry check. These are model evaluations over compatible page sizes, not six machine executions. [Comparison](compare.py) · [Linux ELF mapping and zeroing](https://github.com/torvalds/linux/blob/v6.12/fs/binfmt_elf.c#L329-L416) · [Partial EOF page](https://man7.org/linux/man-pages/man2/mmap.2.html#NOTES)

| Stock original | Page size | New R-X pages | Changed old file-byte VAs | Changed old EOF-zero VAs |
|---|---|---:|---:|---:|
| PPC | 4 KiB | 1 | 34 | 0 |
| PPC | 8–64 KiB | 0 | 44 | 119 |
| SH4 / SPARC | 4 KiB | 1 | 39 | 0 |
| SH4 / SPARC | 8–64 KiB | 0 | 44 | 124 / 119 |
| IA64 / MIPS / MIPSel | 4 KiB | 2 | 34 | 0 |
| IA64 / MIPS / MIPSel | 8 KiB | 1 | 44 | 0 |
| IA64 / MIPS / MIPSel | 16–64 KiB | 0 | 44 | 93 / 174 / 174 |

At PPC offset `0x81c` the original R-X alias reads the on-disk byte 71, while the RW LOAD's BSS reads zero. All six fixtures retain the writable zero-filled bytes before relocations. The first RX segment in each has equal file and memory sizes. Extending a segment with a zero-filled tail would require separate evidence. The first extent can also determine which original values exist. Giving the PPC RX header extents 4096 and 4097 emits identical files. At 4 KiB, original VA `0x10001001` respectively has no owner or reads 105, and the old EOF address respectively has no owner or reads zero. Appending a single byte, independently set to 0 or 85, yields identical source `filePagesWith` answers and two different readings at that same old EOF address in every larger world. [Exact sources and assertions](compare.py)

`Header.compatible` checks congruences. `filePagesWith` checks the winning LOAD, its flags and affine origin; it receives neither file size nor bytes. On stock PPC the actual Lean function accepts the same old EOF origin on both files for 8–64 KiB. `Dynamic.mapped` finds a nominal file-backed owner for a table. Neither function alone gives the above byte observation. [Selected Lean page interpreter](../../../../../editor/Editor/Header.lean) · [Nominal owner and effective reads](../../../../../editor/Editor/Dynamic.lean) · [Lean probe](PageRead.lean) · [Earlier running i386 EOF counterexample](../../../armhf-interpreter-prefix/joint-placement/page-alias/README.md)

For this construction, under its equal first file/memory extents, unchanged base, disjoint rounded growth and unchanged later LOAD rows, a sufficient **source** condition for a nominated old accessible read is `OldReadFrame`. For every byte of that read and every promised source world, elect the original LOAD. For a backed file byte require each final assignment at its offset, computed from the original request and headers, to leave its old value. For a partial-EOF zero require the appended byte at that offset, if any, to equal zero. A later writable zero-filled VA retains its zero because the later row and page ownership there stay fixed. Access flags for these already mapped pages are unchanged. If the observation includes previously absent R-X pages, require the first LOAD's rounded end to stay fixed as well. Startup relocations and loader-populated fields require their own phase-specific interpretation. This condition explains both the subscriber refusals and the independent retained neighbor. It is a sufficient criterion on this shape, not a mechanized Lean theorem. [Realization assignments](../terminal_eof.py) · [Compared page-reading definitions](compare.py)

Replay from the editor repo with its selected Lean on PATH after building the Header module.

```sh
LEAN_PATH="$PWD/editor/.lake/build/lib/lean" PYTHONDONTWRITEBYTECODE=1 \
  python3 research/compact-editor/foreign-path-inventory/active-storage/eof-pages/compare.py
```
