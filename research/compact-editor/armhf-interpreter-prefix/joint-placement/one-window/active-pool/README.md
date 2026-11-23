# Locating the active dynamic string pool after both edits

The original GNU i386 program can read its dynamic string pool but faults on a write of exactly the byte already there. Two successful edits can preserve all four enrolled values and every requested name and still disagree on that store. The test runs the normal interpreter plus RUNPATH command on the same inputs. The inputs carry all four object declarations. One reads their values. Two others start from the process auxiliary vector, find the active PT_DYNAMIC in the program table it names, then read DT_STRTAB. Their instructions differ only by replacing two NOP bytes with the same-byte store. A successful load returns 77. A missing expected table returns 78. [Guest assembly](probe.S) · [Input generator, commands and independent file reads](replay.py) · [Complete results](result.json)

| Original or editor | Four-value guest | Read active pool | Read and store | Emitted bytes |
| --- | ---: | ---: | ---: | ---: |
| Original | 0 | 77 | SIGSEGV | 7,328 |
| C++ master at 2b4b49d36 | 1 | 77 | 77 | 15,520 |
| Selected Lean at c8b905da8 | Refused | Refused | Refused | Prior destination retained |
| Lean writable-backing trial at caf8690a (native SHA prefix) | 0 | 77 | 77 | 20,167 |
| Lean read/execute prefix trial at d03bf93c (native SHA prefix) | 0 | 77 | SIGSEGV | 15,520 |

The source and destination runtime tables must be elected independently. The C++ edit moves PT_DYNAMIC from virtual address 0x8049544 to 0x8047134. The Linux launcher publishes the active program table and its length through AT_PHDR and AT_PHNUM. These test processes used QEMU i386 user emulation and the real i386 glibc. All emitted files resolve the requested interpreter and RUNPATH through file inspection. The original input gets libc through LD_LIBRARY_PATH. Emitted files see libc exclusively through the requested RUNPATH. The probe establishes post-startup access to the selected byte on these executables. An earlier loader phase or a different permission request needs its own observation. [Linux auxiliary-vector construction](https://github.com/torvalds/linux/blob/v6.12/fs/binfmt_elf.c#L220-L230) · [Guest inputs and glibc hashes](../../page-alias/README.md) · [Read-only single-prefix comparison](../readonly-prefix/README.md)

Use the pinned Lean 4.29.1 SDK's Clang and LLD to assemble both independent probes. Pin the C++ source to 2b4b49d36. Its binary in this replay had SHA-256 b2ec1f7e78174dfaf1e19183cac8ce1aec95e0c7109180ae474ecb98b12e97cb. The selected binary had SHA-256 19d131f2c6fe680714cd17bff5c567dad9bad2585b31f5b1b39769657d2dc276. [Command inputs and expected outcomes](replay.py)

```sh
python3 -B replay.py "$CPP" "$SELECTED" "$RW_TRIAL" "$RX_TRIAL" "$QEMU_I386" "$I386_LD" "$I386_LIBC" "$SDK/bin/clang" "$SDK/bin/ld.lld"
```
