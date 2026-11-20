# An unchanged REL row selects a changing callback

On i386, Lean 7542460 successfully sets RUNPATH from `xx/aaa` to `xx/bbb`. Upstream C 2b4b49d does the same. Every selected relocation record, its file and virtual origin, its format and count, and its site are unchanged. Nevertheless the exported program changes its exit value from 35 to 88 on the real guest loader under qemu-i386. Both functions are in the same executable; there are no DT_NEEDED rows. [Source assembly](callback.s) · [Generator, actual commands and target-side assertions](replay.py) · [Results and tool hashes](results.json)

The counted R_386_RELATIVE operation reads an aligned little-endian word at its writable site and adds the load bias. The word also supplies the last four bytes of RUNPATH. Those bytes originally encode `aaa\0`, the linked address 0x616161 of the first local function. The replacement writes `bbb\0`, the address 0x626262 of the second function. The program locates the same relocation row, loads the relocated pointer and calls it. In the matched disjoint control, only the encoded destination address differs between the two input ELFs. The same edited string is produced and the program keeps returning 35. [glibc counted i386 RELATIVE operation](https://github.com/bminor/glibc/blob/glibc-2.39/sysdeps/i386/dl-machine.h#L408-L416) · [Wire data and native values](results.json)

| Source and action | Emitted RUNPATH | Callback result |
|---|---|---:|
| Shared or separate site, set the existing path | xx/aaa | 35 |
| Shared site, ordinary replacement | xx/bbb | 88 |
| Separate site, ordinary replacement | xx/bbb | 35 |
| Shared site plus an existing `axx/bbb` SONAME, ordinary replacement | xx/bbb | 88 |
| Same source, change the RUNPATH index to the SONAME suffix | xx/bbb | 35 |

The final alternative changes a single file byte while retaining the SONAME, REL record and effective implicit addend. It is a witness that this request and callback can both be preserved on an input with another usable string. Keeping the old path storage has a reason on this file: another elected consumer still reads its bytes. Source applicability can use disjointness as a sufficient resource or establish that a proposed representation preserves the consumed addend. The general consumer depends on relocation type, machine and processing phase. For example, eager i386 GLOB_DAT overwrites its destination while RELATIVE reads the previous word, and lazy JMP_SLOT can read the previous word. [Eager and lazy i386 relocation operations](https://github.com/bminor/glibc/blob/glibc-2.39/sysdeps/i386/dl-machine.h#L220-L283) · [Lazy JMP_SLOT](https://github.com/bminor/glibc/blob/glibc-2.39/sysdeps/i386/dl-machine.h#L428-L442)

Sixteen real commands, four source executions and the one-byte constructive alternative are replayed on synthetic mapped ELF files. The source pointer and both possible addends are valid function addresses, and both relocation destinations are aligned writable words. AArch64 host execution, loaded page overlays, cross-architecture relative encodings, and all possible secondary writes require their own reasoning.

```sh
python3 replay.py --as "$I386_AS" --ld "$I386_LD" --host-libs "$HOST_TOOL_LIBS" --guest "$I386_PREFIX" --qemu "$QEMU_I386" --lean "$LEAN_PATCHELF" --upstream "$C_PATCHELF" --out "$OUT"
```

On the aligned `base-alias` source, the requested text has no existing occurrence in the declared string pool. The frozen production trial `5fc065b` refuses this case and preserves the destination. It admits all four unchanged-path requests, both disjoint edits and the stored-suffix alias edit, each with guest exit 35. In the last case its output equals the one-byte independent intervention exactly.

A separate fixture-specific construction realizes `base-alias` too. Place the eight-byte edited pool at file offset and VA 0x1f0, directly after the selected LOAD. Extend both LOAD bounds by eight and update the runtime and linked section pool origins. The old word at 0x1e4 remains in mapped memory. The produced SHA-256 is `8a212f324bb9a941852a38381b72cc6223a1e8205946b0349609a4c8731ee2ea`; the real guest returns 35 and the joined CLI reads `xx/bbb`. This example licenses neither arbitrary zero-filled gaps nor scrubbing the original pool. Replay on the source hash enforced by the script with `python3 relocate-fixture-pool.py SOURCE NEW_OUTPUT PATCHELF QEMU_I386 SYSROOT`. [Fixture construction](relocate-fixture-pool.py).

The same callback also distinguishes retaining packed RELR records from retaining the memory they select. Both a literal packed address and a set bitmap bit in ELF32 select the live word. The unchanged packed records accompany callback 35→88 on both alias sources and 35→35 on the disjoint source. These six edits use the frozen `5fc065b` executable. An initial bitmap fixture incorrectly made the application call through the first packed address instead of the bitmap-selected site; the source itself crashed and was discarded as a witness. The corrected program reads the intended callback site independently of the packed encoding. Run `packed.py` with and without `--bitmap` on the generated fixtures. [Executable construction](packed.py) · [Literal address observations](packed-5fc065b.json) · [Bitmap observations](packed-bitmap-5fc065b.json).

An independent crossed-page experiment also changes the callback while preserving the nominally mapped source word. The Linux guest reads the later LOAD's page, even when that LOAD's nominal byte interval excludes the site. Both directions of error were exercised. [Page election and reached guest](pages/README.md).
