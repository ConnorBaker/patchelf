# A package that still reads its original dependency spelling

The proposed first-SONAME and first-RUNPATH edits worked on a native AArch64 GNU gold library and an i386 GNU BFD library linked with `-z noseparate-code`. Default i386 GNU BFD output distinguished the proposal from upstream. Both flagged insertions refused with `original mapped header and PHT disagree` and preserved the destination. The original program and the flagged upstream edits ran on i386 glibc under QEMU. The checks use the same i386 object files and default page-size choice for both link commands. [Sources and assertions](replay.py) · [Exact binaries, section intervals, errors, hashes and process exits](receipt.json.gz)

| Original DSO | Flagged upstream | Previous Lean | Flagged candidate |
|---|---|---|---|
| AArch64, GNU gold | Both insertions succeed | Both refuse | Both succeed |
| i386, GNU BFD defaults | Both succeed | Both refuse | Both refuse |
| i386, GNU BFD with `-z noseparate-code` | Both succeed | Both refuse | Both succeed |

Each input lacks SONAME and RUNPATH. Its named and linked dynamic string tables share the same section, and the original DYNAMIC and STRTAB program readings select those bytes. On each admitted flagged output the full original `.dynamic` and `.dynstr` intervals retain their bytes. The package itself also reads the original address of the previous dependency spelling through its own ELF header. A second executable calls the provider without that read. This separates an intact export from an intact original spelling. [Package implementation](replay.py)

After setting the first SONAME and then the first RUNPATH, a newly linked importer required `libmoved-product.so.3`. Moving the installation and calling its provider returned 37 through both readers. Replacing `libreader_a.so.1` with `libreader_b.so.1` changed the public dependency reading and both return values to 67. Withdrawing the active provider from the moved directory gave exit 127 at each stage. Unflagged upstream still returned 67 through the direct call, while the original-spelling reader returned its failure code 99. Across all three sources the previous and proposed Lean commands had identical unflagged output file hashes and process results on these requests. [Per-operation results](receipt.json.gz)

Run `python3 replay.py CPP PREVIOUS CANDIDATE CLANG I386_LD I386_SYSROOT QEMU_I386 OUTPUT_JSON` on GNU AArch64 Linux with GNU gold and readelf installed. The replay compiles its own objects, uses the target glibc dynamic linker and removes the package scratch at exit. An extracted GNU cross-linker may need a wrapper setting the library search path for its own host libraries. The measured trial used GNU binutils 2.42 and Ubuntu's i386 glibc 2.39. [Reproduction](replay.py)
