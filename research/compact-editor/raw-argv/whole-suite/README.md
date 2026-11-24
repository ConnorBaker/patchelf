# Raw POSIX arguments through package publication

A clean archive build of `ceb7cec4679214645e9fbfa018036f6705dd715d` produced native SHA-256 `5bbb6bd555a99897022cca8213a84936012b21f04891113d705023ab9c1eea54` with Lean 4.36.0-rc2 on AArch64 Linux. The same operations ran against previous release `1f43e6e48` and upstream `2b4b49d36`. Both Lean binaries have the same six ordered dynamic dependencies. The new native grew by 31,144 bytes. The two changed public modules, C/C++ boundary and Lake build description together grew by 106 source lines since `1f43e6e48`. Proof-distribution costs are measured separately. [Source hashes, executable sizes and linked libraries](result.json.gz)

The raw package test gave the directories `64 69 72 ff` and `64 69 72 ef bf bd` distinct providers returning 37 and 53. Upstream and the new editor chose 37 for the first literal argv spelling and 53 for the second. After moving the package, withdrawing the first provider made only its clients exit 127. The previous editor chose 53 for both literal spellings and chose 37 for the first spelling when read from a response file. The three-way replay also checks input and output filenames, map files, debug output, the qualified NEEDED/NODEFLIB composition and a FIFO response file. Pinned upstream treats the FIFO’s zero stat size as an empty response; the new editor reads the supplied bytes. [Relocated package replay](../replay.py) · [Results](result.json.gz)

In a second package, the first input name ended with byte `ff`, the second input was missing, and a third executable remained available. A real file also occupied the Unicode replacement spelling of the first name. With or without `--no-clobber-old-sections`, C++ and the new editor printed the first original RUNPATH, changed precisely the raw-named file, and reported the raw missing name. The old editor changed the file at the replacement spelling. In all three cases the third file retained its original bytes. After BUILD the running first executable read its own PT_NOTE through `dl_iterate_phdr`. Its cache contained the elected directory’s exact bytes and its provider returned 37 on C++ and the new editor, 53 on the previous editor. Withdrawal distinguished the selected file from its sibling. The same test records a raw map filename and repeated raw symbol whose diagnostics contain bytes `ff` and `fe`. [Independent package and direct byte assertions](multi_cache.py) · [Exact argv, stdout, stderr, modes, file hashes and live descriptors](result.json.gz)

| Check | Measured result |
|---|---|
| Official Automake, 75 entries, seed 2085591 | C++ 65 pass, 0 fail, 10 skip. Both Lean binaries 63 pass, 2 fail, 10 skip. All 74 named verdicts and first diagnostics matched between the two Lean releases. `invalid-elf.sh` and `shared-rpath.sh` remain open. |
| Same-input property harness | 147 editor invocations agreed between the Lean releases on exact output files, stdout, stderr, exit and file mode. All 97 successful edited processes per release printed 42. |
| Maintained tests at `2428f8dc6` | 604 integrated and 366 reference command invocations, 236 readelf calls, 10 real Nix NAR scanner calls and 98 QEMU runs (33 i386, 29 ARMhf, 20 ARM big-endian, 16 AArch64 big-endian). This includes the added direct raw-path and raw symbol-map tests. |
| Native packages | Installed Nix Hello and Conda zstd ran on private copies before and after a package move. Short and long interpreter changes retained their enrolled NAR references. Edited Conda libzstd reported version 10507 and round-tripped 15,000 bytes. Versioned NEEDED, NODEFLIB and SONAME provider/withdrawal tests passed. |
| Original file classification | The public entry gave the upstream diagnostic on the real GNU relocatable object, archive, empty archive, short linker script and long linker script. Its regular executable, PIE and shared-library controls, command order and destination sentinel passed. |

The 16 original foreign fixtures were re-emitted with both Lean binaries on the standalone interpreter edit and on each actual upstream compound command. Every resulting SHA matched the previous receipt. Specialized PPC, MIPS, IA64, Alpha, SPARC and SH4 loaders were last run at the earlier documented revision. [Upstream test inventory and remaining diagnostics](../../../../editor/tests/upstream-suite.json) · [Previous foreign and installed comparison](../../shared-path-inventory/no-clobber/qualified/shared/nodeflib/whole-suite/README.md) · [Header classes and package inputs](../../header-diagnostics/check.py)

The independent process cases can be repeated from the repository root.

```sh
python3 -B research/compact-editor/raw-argv/whole-suite/multi_cache.py "$CPP" "$PREVIOUS" "$CURRENT"
python3 -B research/compact-editor/raw-argv/replay.py --baseline "$PREVIOUS" --upstream "$CPP" --positive "$CURRENT"
python3 -B research/compact-editor/header-diagnostics/check.py "$CPP" "$PREVIOUS" "$CURRENT"
```
