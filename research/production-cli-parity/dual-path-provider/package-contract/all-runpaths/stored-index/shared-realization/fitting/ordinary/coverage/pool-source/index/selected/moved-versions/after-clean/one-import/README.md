# One imported relocation distinguishes two ordinary RPATH placements

A 5,992-byte GNU-ld AArch64 DSO reproduces the version observation from the [Conda libzstd comparison](../README.md). Its exported `probe()` calls glibc's `getpid` through one `R_AARCH64_JUMP_SLOT` and returns 42. The linker gives getpid dynamic-symbol ordinal 1 and emits the version requirement GLIBC_2.17. The control changes only the eight-byte value of DT_VERSYM to 0x2e4, the exclusive end of the first RX LOAD. On 4 KiB Linux the rounded file page continues past this address; the getpid version halfword at 0x2e6 reads zero. This concerns runtime page contents beyond the nominal file extent. The named .gnu.version section still contains 2 for the same ordinal.

| Original and ordinary editor | FORCE `$ORIGIN/../lib` | Fresh getpid halfword | Fresh process probe |
| --- | --- | ---: | ---: |
| Stock link, 74a / 70ce / upstream | All succeed | 2 | 42 |
| Slack pointer, selected 74a | Refuses, sentinel and mode preserved | Original 0 | Original 42 |
| Slack pointer, upstream 2b4b49d3 | Succeeds, rebinds DT_VERSYM to 0x218 | 2 | 42 |
| Slack pointer, 70ce8a2c ordinary VM and native | Succeeds, puts DT_STRTAB at 0x2e7 | 0 | 42 |

At displacements 0 through 4 from RX end, projecting the original pool followed by the requested spelling gives getpid halfwords **28530, 29296, 28672, 0, 0**. Displacement 3 shares the pool's initial NUL with the high byte of the observed halfword. The command test elects the emitted getpid relocation and version pointer again; it accepts any layout preserving that halfword. [Generator, observer and discriminator](check.py) · [Source and actual command hashes, diagnostics and live reads](native.json)

## Permanent regression

Test-only commit `4e34385c38b7a7857c0564a0027b8abe27ceddc8` descends from `70ce8a2c53d26226b56fe4e19aad40a88c8ff392`. The normal local suite discovers `lean/tests/cases/74-cli-rpath-version-word.sh` under its existing glob. The test contains six shell lines, 100 Python lines and one 968-byte compressed DSO. It requires a successful ordinary write to a distinct destination, verifies the requested RPATH, retains the input bytes and checks the original and emitted getpid relocation-selected halfwords. Its compact file-backed 4 KiB reader runs on any Python 3 host. On 4 KiB AArch64 Linux/glibc it additionally resolves the function in a fresh process and reads that halfword from the loaded object via RTLD_DI_LINKMAP. The product test points to the frozen compiler and input recipe at `a66a46061017`. Its additional two comments are the only change from the first VM-tested test revision `e8c6da596`. The previous editor fails on refusal; pinned upstream's different live version word fails the retained-value assertion. The candidate's actual `CLI.runFlags (process := true)` passed using the existing source-bound VM. [Apply-ready test patch](case74.patch.gz)

## Replay

Run `PATCHELF_BIN=/absolute/editor sh lean/tests/cases/74-cli-rpath-version-word.sh` in the test commit. The installed package, a compiler, the upstream editor, and the research repository are unnecessary. To reproduce the comparison from this research directory, run `python3 check.py CANDIDATE result.json --previous SELECTED_74A --upstream CPP_2B4`. The candidate is mandatory. The two comparison executables are optional.

The normal 70ce8a2c executable (SHA256 `d90c3369ad462f0039e070e06f583b048013151c24dee11e5adab1298004593c`) passed case 74 on AArch64 Linux with the live loader probe. The same case returned 1 on each comparison executable for the two distinct reasons above. Replaying both ELF inputs through all three actual native executables produced the exact recorded JSON (SHA256 `17fc6e609839a196a593eff09c148e4dcb86de8087e08eec7fc9f3d73d817f82`), including emitted ELF digests and the live version reads.

The [C file](source.c) and GNU-ld flags below reproduce the 966-byte compressed original fixture on the recorded AArch64 Ubuntu host (GCC 13.3.0, binutils 2.42). The Python generator authenticates the resulting ELF before editing its one pointer. It reproduces both the original source SHA and the product fixture SHA. The large exported array from case 73 was removed after a positive first comparison; the smaller fixture retains only one imported relocation.

```sh
cc -O2 -fPIC -c source.c
ld -shared --hash-style=both --build-id=none -z now -z max-page-size=4096 \
  --disable-new-dtags -soname libsmall.so -rpath '$ORIGIN/' -o plain.so source.o -lc
sha256sum plain.so
# 11b46f7d7fce2c167ddaeb0a953d20da9992ceb6a9781a36e2c023e9e1809e41
```
