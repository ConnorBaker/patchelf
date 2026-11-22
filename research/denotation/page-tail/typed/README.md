# One ELF object has different initial bytes under exec and dlopen

**A real normal growing RPATH SET loses the main program’s named byte.** The marked RX source exits 53. Forcing the literal `$ORIGIN/../lib/long-directory-name` publishes a valid file that prints the requested path and exits 0. The source and output both yield 0 when opened as shared libraries.

On AArch64 Linux 7.0.0-1025-nvidia with 4 KiB pages, a GNU-ld ET_DYN file yields **53** when executed as the main image. In a fresh glibc 2.39 process, opening those very same bytes and reading the exported `sampled` symbol yields **0**. The selected 7a3a11569 Lean object reader returns the all-zero one-byte payload in all ten of its registered interpretations. [Sources and executable assertions](Probe.lean) · [Reproducer](replay.py) · [Full observations](results.json)

The object is a global STT_OBJECT of size 1 in allocated SHT_NOBITS at VA 0x400800, immediately before the segment's memory end. File byte 2048 is 0x35. The RX LOAD starts at file offset 0 and VA 0x400000, has 648 file bytes and 2049 memory bytes. Its last mapped file page includes that physical byte. The machine entry uses an actual byte load and exits with its value. The stripped shared library exports the symbol through DYNSYM; dlsym in the other process independently locates the byte. [Assembly](../probe.s) · [Dynamic link script](dynamic.ld)

| Original and actual fitting RPATH output | File ends at offset 2048 | Appended 0x00 | Appended 0x35 |
|---|---:|---:|---:|
| Linux main, RX | 0 | 0 | 53 |
| Linux main, RWX | 0 | 0 | 0 |
| glibc opened object, RX or RWX | 0 | 0 | 0 |
| Lean mapped symbol in each role, RX or RWX | 0 | 0 | 0 |

Linux v7.0 `elf_load` maps the file page and attempts `padzero`. When clearing a nonwritable mapping fails, execution continues. glibc's opened-object mapper temporarily adds write permission to its private page, zeroes through the requested memory end on this input, and restores the original protection. The marked byte lies inside this requested extent. The neighboring byte beyond it has no STT_OBJECT observation here. [Linux elf_load](https://github.com/torvalds/linux/blob/v7.0/fs/binfmt_elf.c#L394-L428) · [glibc 2.39 opened-object mapping](https://github.com/bminor/glibc/blob/glibc-2.39/elf/dl-map-segments.h#L150-L180)

## Which selected readers consume this value

- On the six static ET_EXEC originals, the lower `objectLocations` elects the named symbol. The selected `initialByte` on the actual LOAD at 4096 reports `.zero`; `objectValues` reports one byte with no nonzero blocks. The public `initialObjects` yields empty as `pathNameSource` does not enroll ET_EXEC here.
- On the ET_DYN inputs and their six normal forced SET outputs the lower result is the same zero. `initialObjectsAt` also consumes the actual symbol. Its linked file-backed object list is empty for NOBITS. The independently decoded runtime DYNSYM list contains symbol 2 with a one-byte zero payload at each role. The public `initialObjects` returns this meaning.
- On this original a single LOAD suffices for the discrepancy. `phtWorlds .both` selects two PHT origins per supported page size using a common list of `LoadPages`. `loadPages` retains readability and drops writability. Both RX and RWX acquire the same zero interval. `initialByte` gives it precedence over the file page, and `objectPayload` has a matching all-zero shortcut. Correcting just the choice of PHT origin or just the latter shortcut would leave the shared wrong byte interpretation for Linux main.

## Normal edit and the acceptance boundary

All eight fitting `--force-rpath --set-rpath . --output DEST SOURCE` commands succeed, print the requested path, validate, and preserve both actual measurements. The tested writer preserves the appended byte when present. A second candidate exposes the scope of its acceptance check. Start with the **unextended** RX input, whose main returns 0. The checker `MappedPathSet.check src s "." true` accepts both its true 2048-byte ordinary output and that output with a single 0x35 appended. Both candidates validate and both have the requested RPATH. The second main returns 53. It is also the true ordinary output for a **different original**, the RX input that already had the marker. These results separate observed file publication, acceptance on a proposed output, and unchanged kernel-visible payload. Structural validity under append does not imply the latter.

The growing ordinary operation independently reaches the same discrepancy without supplying any candidate to the editor. With sources marked at 2048, unextended, zero-marked, RWX-marked, and with the backup marker one byte later, the replay tries the 34-byte relative search path and a separate 256-byte string. All ten edits return success, validate, and read back the requested path. Only the initial RX 53 at offset 2048 changes the observed main exit value, from 53 to 0 in both edits. For the shorter growth, the marked source SHA is `0b0cbd82…` and the emitted SHA is `39a29cc9…`. Growing the RX LOAD changes its file/memory sizes from 0x288/0x801 to 0x104f/0x104f. The same marked symbol now has a genuinely file-backed zero at offset 2048. Lean's source and output page origins differ (`.zero` to `.file 2048`) but both modeled payloads are zero. Each actual mapped path checker accepts its exact issued output. The 256-byte edit likewise changes the RX main return to 0. File growth and permission changes need an activation-specific premise to preserve this named main-image value.

An independent root replay issued the literal growing command to a fresh destination from the frozen original, obtained the same `39a29cc9…` bytes, and reproduced validate, path, both process observations and `MappedPathSet.check`. The exact native comparison used

```sh
patchelf --force-rpath --set-rpath '$ORIGIN/../lib/long-directory-name' --output OUT SOURCE
```

The pinned upstream binary at 2b4b49d36 produces a working alternative. Its 66,385-byte output adds a separate RW LOAD at VA 0x410000 and keeps the original RX file/memory extents. The main still exits 53 and the DSO still reads zero. Selected validation and the full selected mapped path checker both accept these output bytes. Simply replacing offset 2048 in the selected grown output with 53 makes both the main and DSO read 53. This one-byte change cannot preserve both original observations at the common file-backed address. [Two physical alternatives](alternative.json) · [Reproduction](upstream.py)

Run on AArch64 Linux with binutils, the pinned selected native editor (or its .zst archive), and the Lean 4.29.1 SDK. The default regenerates the exact selected MappedPathSet source closure from Git and checks each source against the native compilation ledger. An existing flat source-plus-native-facets prefix can be supplied with `--lib`. Pass `--upstream /path/to/upstream/patchelf` to include the pinned comparison and one-byte ablation.

```sh
python3 -B replay.py --sdk /path/to/sdk/bin --editor /path/to/selected/patchelf.zst
```
