# Selected editor and its package consumers on x86-64 GNU/Linux

The x86-64 executable rebuilt from `78b0b97fa` passes the unchanged upstream `shared-rpath.sh`. Rebuilding the editor from the previous full x86 guest run reproduced its exact binary. On the **same** newly cross-linked GNU library, that older binary fails when its first edit increases the number of `a_symbol_name` strings from three to four. The selected command and upstream keep three, preserve the exported symbol and finish the later growth with one retired string containing `XXXXXXXX`. A separate x86 process successfully calls `foo()` on all three emitted libraries. This run measures one stock script. The 66/4/5 stock totals in the earlier report belong to its earlier guest. [Unmodified upstream script](https://github.com/NixOS/patchelf/blob/2b4b49d36b62690860414dd127f567be4f1f3208/tests/shared-rpath.sh) · [Earlier guest](../joined-6e2c/README.md) · [Raw script results and file sizes](results.json.gz)

**Architecture and cost.** Both editors, the GNU libraries, lookup probes, gzip, dynamic linker and libc were x86-64 Linux executables. QEMU 11.1.2 user mode ran them on an AArch64 Linux 7.0.0 host. The guest process reported glibc 2.39 and `AT_PAGESZ=4096`. The unchanged stock script used the host shell and AArch64 GNU tools targeting ELF x86-64. No VM kernel was booted. Lake generated the ordinary command's 18 C inputs on AArch64. Clang and LLD 22.1.8 compiled them and the unchanged shim for x86-64 against the authenticated official Lean 4.36.0-rc2 x86 runtime. A second cross link reproduced the binary. The initial bundled SDK clang lacked a usable `stddef.h`; the recorded build uses the exact Clang and LLD from the earlier x86 release. [Cross-build recipe](../../cross_build.py) · [Source, tool and artifact fingerprints](results.json.gz)

| Command artifact | Bytes | SHA-256 prefix |
|---|---:|---|
| Selected x86-64 Lean | 8,137,832 | `32c0ab923a78` |
| Matching selected AArch64 Lean | 8,890,008 | `c0cd89c792a3` |
| Reference x86-64 C++, static libstdc++/libgcc and dynamic glibc | 2,015,520 | `7e8e91390d2c` |
| Predecessor x86-64 Lean `893699da6` | 8,133,808 | `1f9a69a3665f` |
| Earlier full-guest x86-64 Lean `6e2c9c9f8` | 8,083,656 | `5b50853e4a22` |

The selected source has 4,121 ordinary Lean lines, 7,107 Lean lines with registered proofs, 110 C++ lines, and 7,354 lines including direct proof package support. Cross-compiling changes the byte size of the command. The ordinary package uses identical Lean source on both architectures. [Selected source measurement](../../../../resolution-note/repeat/direct-bounded-rename.json)

## Which input bytes reach Ubuntu gzip?

We extracted the original 93,424-byte executable from Ubuntu's released `gzip_1.12-1ubuntu3.2_amd64.deb`. Its SHA-256 and those of libc and binutils match the earlier 703 comparison. This time both the editor and gzip execute x86-64 code. Both editors set the 8,201-byte RUNPATH from a regular file with FF in its pathname. Each fresh original, stripped and copied result round-trips 163,840 bytes both with the private libc and after withdrawing it. The loader's `--list` reports the corresponding private or system libc. The compressed stream is 454 bytes in each case. All three selected output files are byte-identical to the earlier 703 outputs from a literal argument. [Previous 703 strip comparison](../strip-packages/section-cursor/README.md) · [Package and loader checks](package.py)

| Ubuntu gzip outcome | Selected Lean | Upstream C++ |
|---|---:|---:|
| Regular response, published ELF | 928,389 | 107,833 |
| After GNU strip | 103,264 | 110,096 |
| After GNU objcopy | 103,264 | 110,096 |
| Piped response with the same bytes | 93,424 | 93,424 |

With the same path supplied to `@/dev/stdin` through a pipe, the selected and C++ outputs equal the original gzip byte for byte. Both bypass the private libc and run. The preceding `893699da6` editor consumes the stream and emits the 928,389-byte file with the full regular RUNPATH. That control distinguishes a changed file observation from the already working placement. [Predecessor and selected output hashes](results.json.gz)

## First DEBUG and versioned symbol rename

A GNU-linker-produced versioned DSO begins with read-only DYNAMIC after RELRO, no DEBUG and no spare row after its terminator. In one command the editors print the original path/NEEDED list, add the first DEBUG, rename both definitions of `vapi` and rename an exported ABS version-label symbol. With and without `--no-clobber-old-sections`, both editors expose the expected set of emitted symbol names. Default lookup returns 22, explicit V1 and V2 return 11 and 22, and an independently relocated function pointer returns 22. The original spelling is absent. The commands make different choices observable through other readers. [GNU package, original section ranges and live observations](package.py) · [Scoped symbol and flag design](../../../../symbol-observation/README.md)

| File observation | Original | Selected, plain / flagged | C++, plain / flagged |
|---|---|---|---|
| Bytes | 15,224 | 15,224 / 15,224 | 22,201 / 22,201 |
| Active DYNAMIC file offset | 12,096 | 11,888 / 11,888 | 17,728 / 17,728 |
| Original DYNAMIC and linked string-pool ranges | Original | Both preserved / both preserved | Both changed / both preserved |
| Live DYNAMIC page | Read-only | Read-only / read-only | Writable / writable |
| Original symbol ordinal now spells | `vapi` | `fresh_package_name` in both | `renamed_version_label` in both |

The initial live DEBUG was absent. Every output presents the expected zero-valued DEBUG slot for this DSO and an adjusted STRTAB pointer after loading. The prior `893699da6` x86 editor prints the original path, refuses the flagged combination, and leaves a pre-existing destination untouched. The selected public command succeeds from those same original bytes. The lookup and placement assertions repeated on a second fresh set of package files. [Exact native observations](results.json.gz)

On an AArch64 Ubuntu host with the pinned AArch64 Lake toolchain, run `./replay.sh /absolute/path/results.json`. The script verifies the released x86 SDK stream, uses only the required static libraries and headers, and removes all private stages. `SDK_ASSET` and `DEBS` allow previously authenticated local inputs. The byte size and SHA-256 of every downloaded package appear in the receipt. [Replay](replay.sh)
