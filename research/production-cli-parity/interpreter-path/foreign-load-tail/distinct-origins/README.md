# Interpreter names at two file origins

On the 71,420-byte MIPS package at Git fixture 471decca, the ordinary f1764a1f setter refuses two sources on which its own growth constructor already produces the requested name for the kernel and the mapped loader. The first has two distinct file origins with identical strings. The second has different bytes after the first NUL. The requested replacement in every case is `/packages/relocated/toolchain/lib/ld.so.1`.

Linux reads PT_INTERP at its file offset, checks the declared size and final NUL, and opens the visible string. Glibc records the name at the run-time address supplied by the main program header. Linux opening the loader and the ELF guest returning its expected exit status are distinct from glibc registering the expected name. The separate host fitting control exercises the registered alias with a real loader lookup. [Linux v6.12](https://github.com/torvalds/linux/blob/v6.12/fs/binfmt_elf.c#L813-L839) · [glibc 2.39](https://github.com/bminor/glibc/blob/glibc-2.39/elf/rtld.c#L1069-L1079) · [Host fitting control](../../glibc-loader-alias/README.md)

| Original | Original reads | Ordinary setter | Existing growth result |
|---|---|---|---|
| Original package, then duplicate name seeded in unused space | Kernel and all five model pages agree | Both succeed; emitted guests return 46 | Requested name |
| One byte changes PT_INTERP file offset from 404 to 4500 | Kernel reads 4500; mapped reader reads 404. Visible names agree, including the changed-suffix variant | Refuses; sentinel intact | Separate section-owner check refuses |
| Rounded LOAD covers only the mapped name differently | Kernel and nominal section read 4500; mapped loader reads 16788. Cases cover identical strings, a different suffix, and a different visible old name | All refuse; sentinel intact | All succeed. Fresh kernel, section and the one supported 4096-byte page give the requested name. All outputs run and return 46 |
| Same physical origin, final declared byte nonzero | Origin check alone succeeds on five pages; kernel pathname validation fails | Refuses | Refuses |

The third case preserves a canonical main program table and sorted LOAD virtual addresses. The old visible-name mismatch is repaired by the same growth constructor. For replacement, the independently elected **result** names are controlling. Requiring the old names to match restricts the source family. Publish a common value check after each successful setter branch, including fitting/rebind. A full interpretation also has to re-elect the program table itself when its mapped backing differs from the nominal table. This experiment keeps f176's existing canonical-table restriction. [Source, command and guest records](result.json) · [Actual mapped reads](roles.log)

A separate one-byte program owner distinguishes physical overlap from changed observation. Both owners trigger the original exclusion. To measure the counterfactual, restore the owner's exact source header on the ordinary package's growth output. At the old terminator all five mapped reads and the file read remain zero. Moving only this owner to the live letter changes all six reads from 108 to zero. Both constructed comparison files still return 46. These two files are explicit reference images assembled for the comparison. [File and mapped byte observations](watch.log)

`Names.lean` uses the existing kernel interpreter, page election, bytewise mapped reader and first-NUL string theorem. Its value check and common world traversal occupy 13 definition lines, versus 10 for the f176 origin checker. The 38-line complete research module includes a diagnostic independent string walk bounded at 4096 and a kernel-checked equation for the mapped byte prefix. Its transitive product input is eight modules, 2,695 physical lines. It changes zero product lines. This comparison establishes a useful observation and runnable placements; it supplies neither an all-input equivalence nor a source success theorem for general placement.

Reproduce using Lean 4.29.1, the source-bound f1764a1f library and ordinary editor, and a MIPS little-endian Linux guest sysroot/qemu. The recorded editor was the actual Main interpreter with the product FFI. The runner uses the immutable Git package and providers and performs its edits under a temporary directory. The complete product closure is recorded in the [parent inventory](../bindings.json.gz).

```sh
PYTHONDONTWRITEBYTECODE=1 python3 replay.py --sdk /path/to/sdk/bin --lib /path/to/lib/lean --editor /path/to/editor --qemu /path/to/qemu-mipsel-static --sysroot /path/to/mipsel-linux-gnu
```

## Fitting retarget and a mapped program payload

On successor ee667bc1 the ordinary setter successfully replaces the name with `/lib/ld.xx.1`. A one-byte OS-specific program has file offset 0x840, whose content remains zero. Its virtual address 0x40005c maps the low byte of PT_INTERP.p_vaddr. Retargeting changes the original 224 to 148 under each of the five actual mapped page interpretations. Two bytes later the otherwise identical watcher reads 64 before and after. All four guest executions returned 46. This distinguishes the physical preservation promised by `retainInterpreterPayloads` from an independently requested mapped observation. The private program type has no demonstrated native consumer.

Run `python3 retarget.py /path/to/ee667-editor /path/to/lean /path/to/ee667/lib/lean`. The probe calls the successor's actual `ClassView.interpreterWorldValues` and `runtimeBytes`.
