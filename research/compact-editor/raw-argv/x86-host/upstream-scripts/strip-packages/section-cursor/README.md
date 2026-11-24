# Ubuntu package RUNPATH through GNU strip and objcopy

An 8,201-byte RUNPATH on Ubuntu amd64 gzip survives the ordinary edit, GNU strip and GNU objcopy. All three files select the requested private libc when present, fall back to the guest system libc when withdrawn, and gzip round-trips 163,840 input bytes in both environments. The same check passes on native Ubuntu arm64 gzip and bzip2 and on an independently linked GNU executable with 333,333 bytes of BSS. The selected editor is `70333467d10fb93de6a7c44b5224e742ad4e18c4`, SHA-256 `2b4cf74384d035b066496ce7152c73070d53161aba7ce47286083f69e80722ca`. [Full hashes and readings](results.txt)

| Source | Issued bytes | GNU strip | GNU objcopy |
|---|---:|---:|---:|
| Ubuntu amd64 gzip | 928,389 | 103,264 | 103,264 |
| Ubuntu arm64 gzip | 1,059,076 | 143,608 | 143,608 |
| Ubuntu arm64 bzip2 | 206,034 | 77,152 | 77,152 |
| Independent arm64 executable | 353,008 | 14,984 | 17,872 |

## What the two placements predict

GNU BFD 2.42 reconstructs segment mappings from the sections it copies. In a separately loaded program table, it accounts for the PHT at its file allocation cursor, aligns the following section and adjusts the segment VA for any gap. On amd64 gzip the last allocated, file-backed section has file end 91,160, or 1,048 modulo 4,096. The previous writable LOAD's nominal memory end is 915,472. The editor can derive the cursor residue directly from original sections with positive file size, SHF_ALLOC and a complete affine backing in an original LOAD. The replay independently decodes the emitted PHT, PT_PHDR, PT_LOADs, .dynamic, DT_STRTAB, DT_STRSZ and .dynstr before invoking the actual program. This establishes the reconstruction on those package and tool inputs. [BFD section mapping](https://gnu.googlesource.com/binutils-gdb/+/refs/tags/binutils-2_42/bfd/elf.c#8298) · [PHT allocation](https://gnu.googlesource.com/binutils-gdb/+/refs/tags/binutils-2_42/bfd/elf.c#6302) · [Allocated section placement](https://gnu.googlesource.com/binutils-gdb/+/refs/tags/binutils-2_42/bfd/elf.c#6392)

- **Clearance control.** On `17b7f02a6`, replacing the ordinary default lower bound `max (base+src.size) endVA` by `max (base+src.size) (endVA+align)` yields native `71cf537b5dda`. It places the new PHT at VA 921,600. GNU strip moves it to VA 918,552 and emits a .dynstr LMA-adjustment warning. The three package files still select their providers and run. The amd64 outputs measure 931,437 bytes before strip and 106,312 afterward. This rules out a requirement that strip preserve the issued PHT address.
- **Section cursor.** The candidate selects PHT VA 918,552 immediately. BFD moves the table physically from 918,552 to 91,160. Its virtual address and the entire named and mapped string table agree in all three files. The 784-byte PHT stays clear of the preceding BSS. Strip and objcopy emit no warning on this input. The historical `17b-sections.patch` gives native `33d071a3ef3d`; the f776 version scopes the rule to fresh string-pool placement. On f776, shorter names that fit produce the original 93,424-byte size, and requests of at least 16,000 and 66,000 bytes also survive the distro workload. Old controls for the split allocation and fixed-header alternative remain in the [earlier package comparison](../README.md) and [arm64 tail comparison](../fixed-header/README.md).
- **Arithmetic.** When the existing affine start is aligned, the proposed start is the least position above it with the original section-end residue. `Residue.lean` applies the existing `CongruentPlacement.least` theorem. Choosing the source sections and showing that BFD copies them remain separate requirements. An explicit page size, a subscriber covering any e_phoff byte, a new PT_NOTE, an incompatible field alignment, or exceeding the existing 4 MiB joint-layout bound suppresses the shift. The successful tail placements still take priority. [Arithmetic proof](Residue.lean) · [Cursor delta](fd0e-cursor.patch)

## Publication, fallback and flags

The corrected pool branch first tries the section residue, runs the existing width, placement and whole plan-plus-pool-field retention checks, and retries the original placement if that attempt fails. The resource test concerns e_phoff only at the point that chooses the residue. It does not grant a write to every field containing a file or memory address.

A normal GNU-linked AArch64 program declares a one-byte object at the low byte of the DT_STRTAB value; its code reads the byte after startup and accesses the last byte of BSS. On the original it prints `48 17`. The cursor-only implementation (`785ae7b68d39`) refuses the edit because the new pointer changes that byte. The fallback and integrated editors publish SHA-256 `ef542f68de6ebb988d9fd9e4d68e497447d1f7a31b8b221e3db700ad9a1488de`; the process still prints `48 17` and the editor reads back all 8,201 RUNPATH bytes. Upstream `2b4b49d36` publishes the requested path and its process reads `184 17`. Adding --print-rpath prints the original path and produces the same file for each editor. [Source](field.c) · [Linker script](field.ld)

`Admission.carries` proves that every success of the incumbent `place` yields success of the new `place` on the same image, pool, optional memory resource, page-size argument and move flag. The two result schedules may differ. `before` and `after` identify the extracted old and actual new choices by definitional equality. `Baseline.unchanged` also identifies default freshPlace as the fd0e computation on every input. These are placement-level conclusions. A later active-name, memory or startup check in Dynamic.realize or Main can still refuse an earlier successful placement. Public success here is measured on the actual package matrix. [Proof and materializer](proof.py) · [Kernel results](kernel.txt)

On a pristine amd64 gzip with no original path, adding --no-clobber-old-sections refuses at the debugger startup-mapping guard and leaves the destination untouched. With --print-rpath the emitted stdout is one newline; with --print-interpreter it is the original interpreter. A preliminary normal SET to the existing string `libc.so.6` creates an old path shared with NEEDED. The flagged long SET preserves the entire original 851-byte .dynstr window, prints `libc.so.6` when requested, and produces exactly the same SHA-256 as the bare long SET, `cd7fe3fb3fdb9ce167c58e9fff78e70bb1857493942d4774327c9f7f131f2bcb`. If the preliminary SET installs the independently owned spelling `$ORIGIN/s`, nine retired original path bytes become X and the adjacent NUL survives. All three issued/stripped/copied files in each admitted family pass fresh reading, provider selection and withdrawal. The strict-only retired-extent comparison has a separate all-input equality. [Flag and byte tests](replay.py) · [Expected-pair comparator](../../../../../shared-path-inventory/source-capacity/retired-extents/expected-pair/README.md)

## Other ordinary callers and cost

The first Nix zlib cache BUILD uses the unchanged default allocator. Its original six-row certificate still qualifies. The selected PHT file/VA is 262,144, the 212-byte cache starts at 262,592, and its actual active NOTE is the eighth row. Either reading the original low e_phoff byte or reading the adjacent byte reproduces the original two outcomes, 262,656 and 262,592 respectively. The named cache, all five enrolled mapped readings, and the loaded library version 1.3.2 agree with the bound stock cache output `4d288300be8dec68f49cce02886fbbd36fa9f02e67f34e9aaabfdc260a8fb43d`. This original-file law is restricted to its declared six-row geometry, separate from filesystem resolution and later metadata edits. [Original certificate and live probe](../../../../../resolution-note/first-build/affine-resource/README.md)

The independent f776 branch added permission checks for DYNAMIC movement while introducing a first DEBUG tag. With and without the section-cursor experiment there, the two original RELRO cases refuse and retain the old destination. Both non-RELRO cases acquire a nonzero live DEBUG pointer in the original writable-DYNAMIC/read-only-PHT permissions. The recovered pointer is a process observation, distinct from static flags and the file's zero value. Those f776 DEBUG changes are absent from the fd0e joint patch. [Matched four runs](f776-debug.log) · [f776 delta](f776.patch)

| Source | Ordinary Lean | Lean with registered proofs | Native SHA-256 prefix |
|---|---:|---:|---|
| fd0e939c8 | 4,051 | 7,071 | see selected release |
| fd0e with cursor, retry and strict extent rewrite | 4,057 | 7,077 | 3fdd6245cf25 |
| 70333467d with shared ordered section reads | 4,049 | 7,069 | 2b4cf74384d0 |

The cursor/retry adds 11 physical lines. The separate strict rewrite saves five. The joint patch has SHA-256 `48de3c63caf3badfb359d97d33ccaf27f1fd752371b37025259ee55bff704e9a` and produces Dynamic.lean SHA-256 `2a59cb6e09f82793c2d4db08389e609b3f511b7e04c943ecf750d8519866da54` on fd0e. The optional arm64 in-place tail is absent in both final binaries. The research-only placement comparison materializes 117 lines for the old default allocator and 75 for the old/new caller and proof; the registered editor excludes both modules. The integrated editor has 33 registered names for 32 distinct statements. [Joint patch](fd0e-joint.patch) · [Integrated release](../../../../../resolution-note/repeat/direct-section-placement.json)

## Replay

On the Ubuntu arm64 host, use the released editor and the amd64 Ubuntu gzip 1.12-1ubuntu3.2, amd64 libc6 2.39-0ubuntu8.12 and arm64 binutils-x86-64-linux-gnu 2.42-4ubuntu2.10 debs. `replay.py` checks all three package digests, uses fresh private extraction and runs the host GNU linker, strip/objcopy, AArch64 glibc and QEMU's amd64 guest glibc. Override QEMU_X86_64 if required. For the independent upstream comparator, build an archive of `2b4b49d36` using CMake Release and pass the resulting executable using --upstream.

```sh
python3 replay.py /absolute/path/to/patchelf gzip.deb libc6.deb cross-binutils.deb
```

For the intermediate build, apply fd0e-joint.patch in a private archive of fd0e939c8, then use Lean 4.36.0-rc2 and `lake build patchelf Editor:shared Editor.DynamicPrefixProof`. For 70333467d use its Git archive directly. To independently run the placement kernels and the selected Nix zlib first BUILD, point the second argument at the built Batteries dependency of the pinned editor proof release. The original output descriptor also requires the Nix glibc paths present on the measured system.

```sh
python3 proof.py /absolute/path/to/editor /absolute/path/to/batteries/.lake/build/lib/lean
```

To reproduce the independently vetoed proposal, apply `without-retry.patch` after `fd0e-joint.patch`, rebuild and provide that executable with --optimistic. The C++ and pre-fallback switches add comparisons only. For the historic f776 DEBUG comparison, apply `f776.patch` to that source in a separate archive, build, then run `debug.py /path/to/first-move BASE TRIAL` from a private directory; the first argument is the research directory containing the matched `protection.py` and `packages.py` fixtures. The f776 native and its scoped trial were `1cf8e4d176e3` and `e05d503d5322`. Complete ordinary binaries, debs and build trees are disposable.
