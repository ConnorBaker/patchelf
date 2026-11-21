# Grouped OSABI and search path on the installed AArch64 Nix executable and upstream i386

The observed command uses Linux OSABI (header byte 7 = 3) and appends `$ORIGIN/libs` to the original RUNPATH, or sets that path when the input has none. The real Nix executable lies below a shell wrapper in the install. The original is SHA-256 `099b6b11e5063e0dedf60106a73ce6267634182cbf6b41d888d660c07f4adb1d`, ELF64 little-endian AArch64. The i386 input is upstream's unchanged `tests/no-rpath-prebuild/no-rpath-i386` at `2b4b49d3`. Both started with System V OSABI.

| Literal operation | Nix AArch64, both Lean editors and upstream | i386, both Lean editors | i386, upstream |
| --- | --- | --- | --- |
| OSABI alone; path alone | Both pass | Both pass | Both pass |
| OSABI and path, either argument order | Both orders pass | Both return 1, `not64Bit` | Both orders pass |
| Both edits and both print flags | Prints original OSABI and path, publishes requested file | Same refusal, empty stdout | Prints System V and empty path, publishes requested file |
| Unknown OSABI with path edit | Refuses, preserves sentinel | Earlier class parse refusal, preserves sentinel | Refuses, preserves sentinel |

All three edited Nix files ran `--version` and reported 2.36.0pre20261113_602cd88. The independent reader followed SHT_DYNAMIC's linked pool and PT_DYNAMIC's DT_STRTAB/DT_STRSZ inside its LOAD. It found the requested RUNPATH and Linux OSABI, unchanged ABI version, and the same ordered thirteen NEEDED names on each reading. Both flag orders and optional prints gave identical bytes within each editor. Both Lean versions produced identical files; the upstream layout differs while achieving the same observations. The i386 upstream output likewise satisfies both readers. Its Lean standalone successes isolate an interaction gap. The control never writes the installed store file. [Originals, actual argv outcomes and reopened names](results.json.gz) · [Reproduce all 36 editor calls](replay.py)

The legacy ELF64 flag step writes header byte 7 directly (`Flags.lean` lines 177–183 on f400). The class action separately checks whether the header overlaps another ELF record. The installed Nix file has no spare PT_NULL, and its existing NOTE and GNU_EH_FRAME data start beyond the header. It supplies no positive evidence for the byte-7 alias frame on ELF64. Preserve the successful AArch64 publication and print timing when extending the MIPS route. The i386 compound remains a separate outstanding case. [MIPS protected-byte discriminator and upstream sequencing](../README.md)

Run `python3 replay.py /tmp/nonmips-results.json` in a checkout containing the upstream commit, with the two archived Lean editors, the pinned C++ reference, and the store path named in the script available. The test opens the compressed Lean binaries through private memory file descriptors and uses temporary, separate destination files. The Python readback covers the declared nominal LOAD geometry on these two originals; the Nix process run independently checks startup on the host.
