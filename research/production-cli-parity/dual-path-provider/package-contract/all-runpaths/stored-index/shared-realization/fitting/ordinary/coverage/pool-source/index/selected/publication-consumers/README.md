# What a moved package observes across three string-pool layouts

The same forced RPATH edit gives three different ELF files with the same measured package behavior. Clearing eight non-loaded bytes in the original Conda libzstd makes the preferred Lean writer eligible. Applying the edit before clearing those eight bytes produces a smaller file, byte-identical to the independently qualified moved-pool realization on the changed original. Pinned upstream produces a third layout. The order of operations therefore matters for file identity. Both orders realize the path request for the tested loader contexts. [Exact ordinary editor executions](editors.json) · [Output coordinates, consumer results and hashes](results.json).

| File | DT_RPATH | String pool VA | Size in bytes |
| --- | --- | ---: | ---: |
| Changed original | `$ORIGIN/`  | 0x7238 | 1,103,584 |
| Selected ordinary command | `$ORIGIN/../lib`  | 0x120000 | 1,130,984 |
| Qualified moved pool | `$ORIGIN/../lib`  | 0xf0068 | 1,103,584 |
| Upstream master | `$ORIGIN/../lib`  | 0x122080 | 1,137,577 |

Each library sits beside its peers one directory below a package root. The package and a directory on `LD_LIBRARY_PATH` each contain a distinct file with the same bytes and `libpthread.so.0` SONAME. We identify the mapped file by filesystem identity. Each of four libraries runs in a fresh child before and after renaming the entire package directory, both with and without the competing library preloaded. In all 16 processes we call libzstd and read the relocated pointer from its actual `pthread_create` slot. [Process driver](package.py) · [Compression and version-byte workload](../moved-versions/after-clean/native-load.py).

| Process context | Original selects | Each edited library selects |
| --- | --- | --- |
| Both providers available, neither initially mapped | Competing file | Package-private file |
| Competing provider already mapped | Competing file | Competing file |

The selected dependency file and the definition supplying a symbol are separate queries. On these AArch64 glibc 2.39 runs, the live slot pointed into `libc.so.6` every time, including when the private `libpthread.so.0` was mapped. The first probe looked only in JMPREL and found no slot. On these files the binding is an `R_AARCH64_GLOB_DAT` in DT_RELA at virtual address 0x10fa98. We resolve its symbol through DT_SYMTAB and DT_STRTAB, use the loaded DSO’s bias to read the relocated pointer, and verify its owner with `dladdr`. glibc integrated pthread functionality into libc in 2.34. Each loaded library also returned version 10507, round-tripped 15,000 bytes and exposed the same 1,272 runtime version bytes. These runs establish the two enrolled dependency contexts and one actual relocation. [Measured observations](results.json) · [glibc release record](https://sourceware.org/pipermail/libc-announce/2021/000032.html) · [Loader search order](https://man7.org/linux/man-pages/man8/ld.so.8.html).

For a publication proof, quantify over the bytes returned by the winning realization. At the ELF level, read the requested RPATH and retained meaning on that file. To ask which dependency a package actually loads, supply its location, available providers and previously loaded objects. To ask where a particular import binds, also identify the relocation and read the resulting slot. A proof requiring the smaller file's size or pool coordinate excludes a working public result. A check limited to successful compression misses the change from the competing to the private dependency. [Source-qualified moved-pool proof](../checked-move/README.md) · [Publication and file observations on the same source](../flag-publication/README.md).

## A publication refusal hides a working result

On the same modified original, replace the GNU_STACK program row with an OS-specific segment covering one byte of the ELF header. At file offset 40 the original byte is 32. The preferred extension changes it to 40 when the section-header table moves. The smaller mover preserves 32. The earlier executable `70ce8a2c5` returns an OS-payload error and leaves the existing destination’s contents, permissions and modification time intact. The alternative is the actual mover output accepted by the separate publication certificate. We loaded that exact file, SHA-256 `a2623160b4866425a23de82486a00da0737ce2f1ffd9d507c322c42b2ee0fbf8`. Eight further fresh processes reproduced the requested search behavior and the retained version bytes and relocation binding. [Witness and workload](os-witness.json) · [Selected command replay](replay.py).

| One enrolled byte in the original | Preferred extension | Moved pool | Selected command |
| --- | --- | --- | --- |
| 40, low byte of e_shoff | Changes the observed byte | Preserves the byte and qualifies | Refuses before publishing |
| 43, another byte of e_shoff | Preserves the byte | Preserves the byte and qualifies | Publishes the preferred result |
| 96, the first LOAD’s p_filesz | Preserves the byte | Changes the byte; the move qualifier declines | Publishes the preferred result |

These are synthetic one-byte OS payloads on a runnable package library. The 40 case demonstrates a missed solution when a chooser commits to a layout before checking the consumer common to every successful publication. The 96 case gives the converse. Always choosing the smaller file also loses an admitted solution. The proposed decision is to run each applicable realization through its actual semantic checks, choose a certified result, then perform its filesystem effects once. Integration `173b2401a` now selects the checked smaller output in case 40 and the earlier winner in case 43. [Actual header reads and admitted results](../flag-publication/README.md).

## When the same RPATH changes the default dependency search

Both `6873e3f04` and `3785b44c4` produced exactly the same two normal files. The outputs retain `DT_FLAGS_1 = 1`. Their string pools occupy different locations. In each output changing byte 1,045,593 sets only `DF_1_NODEFLIB`, leaving the requested RPATH intact. The real ordinary preparation accepts both supplied alternatives. The full mapped-path policy check rejects them. The normal constructors produced the original two outputs. [Four file hashes and process results](default-provider.json).

| Available libpthread.so.0 | Both normal outputs | Both altered files |
| --- | --- | --- |
| Only in a system default directory | Load the system provider | Fail in dlopen |
| Also beside the package under its RPATH | Load the package provider | Load the package provider |
| System provider preloaded, no package copy | Use the resident provider | Use the resident provider |

Each cell represents two fresh AArch64 glibc 2.39 processes. Successful cases verify the mapped provider by file identity, call libzstd and round-trip 15,000 bytes. The glibc loader consults the flag both when considering a default-directory cache hit and when searching its system directories. For a package contract that retains default lookup, preserving this bit can be observed even when private-provider and preload controls agree. A proof for a public writer must establish that its chosen layout preserves the enrolled policy. These supplied alternatives distinguish that obligation without attributing a failure to the actual constructor. [glibc 2.39 loader source](https://github.com/bminor/glibc/blob/glibc-2.39/elf/dl-load.c) · [Replay from the pinned native editor and installed package](default-provider.py).

```sh
python3 -IS default-provider.py --installed "$CONDA_LIBZSTD_1_5_7" \
  --native "$NATIVE_6873" --provider "$SYSTEM_LIBPTHREAD"
```

## Replay

Use the pinned AArch64 package input and system compatibility library recorded in the results. The script compiles the three upstream source files from the pinned Git tree, checks the selected Lean executable digest, reproduces the four initial file hashes, the three OS payload controls and all 24 process observations, and removes its temporary trees. The reference record used GCC 13 on glibc 2.39. The script accepts either the native Lean executable or its archived zstd file. [Replay driver](replay.py).

```sh
python3 -IS replay.py --repo "$PATCHELF_REPO" --native "$SELECTED_NATIVE" \
  --installed "$CONDA_LIBZSTD_1_5_7" --provider "$SYSTEM_LIBPTHREAD"
```
