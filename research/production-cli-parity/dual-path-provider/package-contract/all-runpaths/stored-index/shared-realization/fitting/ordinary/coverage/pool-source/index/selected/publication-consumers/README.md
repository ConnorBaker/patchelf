# What a moved package observes across three string-pool layouts

The same forced RPATH edit gives three different ELF files with the same measured package behavior. Clearing eight non-loaded bytes in the original Conda libzstd makes the preferred Lean writer eligible. Applying the edit before clearing those eight bytes produces a smaller file, byte-identical to the independently qualified moved-pool realization on the changed original. Pinned upstream produces a third layout. The order of operations therefore matters for file identity. Both orders realize the path request for the tested loader contexts. [Exact ordinary editor executions](editors.json) · [Output coordinates, consumer results and hashes](results.json).

| File | DT_RPATH | String pool VA | Size in bytes |
| --- | --- | ---: | ---: |
| Changed original | `$ORIGIN/` | 0x7238 | 1,103,584 |
| Selected ordinary command | `$ORIGIN/../lib` | 0x120000 | 1,130,984 |
| Qualified moved pool | `$ORIGIN/../lib` | 0xf0068 | 1,103,584 |
| Upstream master | `$ORIGIN/../lib` | 0x122000 | See [file record](results.json) |

Each library sits beside its peers one directory below a package root. The package and a directory on `LD_LIBRARY_PATH` each contain a distinct file with the same bytes and `libpthread.so.0` SONAME. We identify the mapped file by filesystem identity. Each of four libraries runs in a fresh child before and after renaming the entire package directory, both with and without the competing library preloaded. In all 16 processes we call libzstd and read the relocated pointer from its actual `pthread_create` slot. [Process driver](package.py) · [Compression and version-byte workload](../moved-versions/after-clean/native-load.py).

| Process context | Original selects | Each edited library selects |
| --- | --- | --- |
| Both providers available, neither initially mapped | Competing file | Package-private file |
| Competing provider already mapped | Competing file | Competing file |

The selected dependency file and the definition supplying a symbol are separate queries. On these AArch64 glibc 2.39 runs, the live slot pointed into `libc.so.6` every time, including when the private `libpthread.so.0` was mapped. The first probe looked only in JMPREL and found no slot. On these files the binding is an `R_AARCH64_GLOB_DAT` in DT_RELA at virtual address 0x10fa98. We resolve its symbol through DT_SYMTAB and DT_STRTAB, use the loaded DSO’s bias to read the relocated pointer, and verify its owner with `dladdr`. glibc integrated pthread functionality into libc in 2.34. Each loaded library also returned version 10507, round-tripped 15,000 bytes and exposed the same 1,272 runtime version bytes. These runs establish the two enrolled dependency contexts and one actual relocation. [Measured observations](results.json) · [glibc release record](https://sourceware.org/pipermail/libc-announce/2021/000032.html) · [Loader search order](https://man7.org/linux/man-pages/man8/ld.so.8.html).

For a publication proof, quantify over the bytes returned by the winning realization. At the ELF level, read the requested RPATH and retained meaning on that file. To ask which dependency a package actually loads, supply its location, available providers and previously loaded objects. To ask where a particular import binds, also identify the relocation and read the resulting slot. A proof requiring the smaller file's size or pool coordinate excludes a working public result. A check limited to successful compression misses the change from the competing to the private dependency. [Source-qualified moved-pool proof](../checked-move/README.md) · [Publication and file observations on the same source](../flag-publication/README.md).

## Replay

Use the pinned AArch64 package input and system compatibility library recorded in the results. The script compiles the three upstream source files from the pinned Git tree, checks the selected Lean executable digest, reproduces all four file hashes and all process observations, and removes its temporary trees. The reference record used GCC 13 on glibc 2.39. The script accepts either the native Lean executable or its archived zstd file. [Replay driver](replay.py).

```sh
python3 -IS replay.py --repo "$PATCHELF_REPO" --native "$SELECTED_NATIVE" \
  --installed "$CONDA_LIBZSTD_1_5_7" --provider "$SYSTEM_LIBPTHREAD"
```
