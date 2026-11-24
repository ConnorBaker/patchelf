# Editing a package before GNU strip

A release pipeline can strip an ELF after setting its RUNPATH. For Ubuntu gzip 1.12-1ubuntu3.2, the package observation is whether compressing 163,840 bytes produces a stream that decompresses to the original input. The comparison used the same package, input and GNU binutils for each editor on each architecture. The Lean editor was the selected 17b7f02a6 executable. The amd64 package ran under QEMU user mode with Ubuntu libc6. The arm64 package ran natively. The original files were 93,424 and 134,024 bytes respectively. [Inputs, hashes and process outcomes](observations.json.gz) · [Package operations](distro.py)

At 8,201 RUNPATH bytes every edited gzip completed the round trip before stripping. GNU strip completed on all six files. The selected amd64 output still printed its version after stripping but produced no compressed stream. A trial that separates the new string pool from the program-header table saved space before stripping, but its stripped file failed to start on either architecture. Upstream completed both round trips. These results rule out choosing the allocation solely by its initial file size. The cause of the downstream change remains open. [Trial](split.patch) · [Measurements](observations.json.gz)

| Editor | amd64 edited bytes | amd64 bytes after strip | amd64 round trip after strip | arm64 edited bytes | arm64 round trip after strip |
| --- | ---: | ---: | --- | ---: | --- |
| Upstream 2b4b49d36 | 107,833 | 110,096 | succeeds | 210,049 | succeeds |
| Lean 17b7f02a6 | 927,341 | 106,312 | fails | 1,058,164 | succeeds |
| Separate placement trial | 103,261 | 105,528 | fails to start | 205,636 | fails to start |

On the two stock x86 layout tests' GNU-linked executables the selected Lean editor fit an 800-byte RUNPATH in the original 18,288 bytes. The packages survived GNU strip, separate debug information, a second path edit, relocation and withdrawal. GNU addr2line found the original source location. Those scripts alone cannot decide which placement works for an installed package. [Fixture operations](profile.py) · [Original full-system suite](../joined-6e2c/README.md)

To repeat, put private copies of both scripts and the editor executables named selected, upstream and optionally split in one working directory. Extract the recorded Ubuntu gzip packages into package (amd64) and arm (arm64), the amd64 libc package into guest, and the AArch64-host GNU x86 binutils package into cross. Provide the QEMU executable named in the harness or set its path to the local installation. Run `python3 distro.py amd64 selected 1600 8192 16000 66000` and change the architecture and editor for the other comparisons. The requested length is a lower bound. The path ends at a complete directory component. The receipt binds both drivers, the editors, the distribution packages and the measured ELF files.
