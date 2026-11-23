# A declared DYNAMIC word after loader startup

Revision `97205c503` accepts a RUNPATH removal on an AArch64 PIE whose code observes a four-byte object in the high half of a DYNAMIC operand. The observed bytes are all zero in both files. With a writable PT_DYNAMIC, the original process exits 61 and its edited counterpart exits 60 when the selected DT_STRTAB moves off that address. Moving it onto the address gives 60 → 61. DT_SYMTAB gives the same two changes. These are four incorrect ordinary successes under the declared post-startup observation.

The GNU linker fixes the code's reference at `_DYNAMIC + 16*i + 12`. The fixture enrolls that four-byte object under its original SHT_SYMTAB occurrence and .dynamic owner. It retains the instructions, static address and name. A freestanding main reads the object at entry after the system interpreter has run. It reports the actual uint32 value and the runtime address of its original .dynamic. For each process separately, subtracting the declared .dynamic VA from the reported address gives its load bias. Every nonzero word equaled the upper 32 bits of that process's bias plus the selected original operand. The source uses GNU bfd, `-nostdlib -fPIE -pie -Wl,-z,norelro`. Toggling only PF_W in PT_DYNAMIC leaves its underlying LOAD writable. All 17 read-only cases yielded zero at startup before and after editing. The native interpreter was Ubuntu glibc 2.39-0ubuntu8.9 on AArch64, SHA-256 `390027e5f45f236bd1838bc54bf464c5ff01d260ab9f8b415ea8276641bce505`. [Original generator and process verifier](../../../../editor/tests/startup_words.py)

## Shared permission

At a fixed operand position, the executable distinguishes an unchanged file value, a debugger publication, and a value of the form `(load bias + original operand) mod 2^(ELF word bits)`. If a declared reader covers the word, the ordinary row editor requires the same startup expression at that position and retains its original file bytes on the observed range. If a change introduces a write in a previously unwritten loader context, the effective LOAD supplying the new operand must be writable throughout. Equal biased expressions can use different tags. A move from raw to biased cannot be certified just by comparing the two input file encodings. Both prefix insertion and deletion use this rule. [Selected implementation](../../../../editor/Editor/Dynamic.lean)

On glibc 2.39 the last occurrence of each canonical tag supplies its operand. With nonzero bias and a loader-adjustable DYNAMIC table, the generic code adds the bias to HASH, PLTGOT, STRTAB, SYMTAB, RELR, JMPREL, VERSYM and GNU_HASH, even for an originally zero operand. It separately adjusts nonzero RELA or REL on the ABI supporting that form. The program-header PF_W flag determines table read-only status on this native host. The platform option `DL_RO_DYN_SECTION` suppresses in-place adjustment on glibc MIPS and RISC-V. The selected code models that exception; other architecture-specific dynamic writes, static loader bootstrap and libc-specific initialization require their own source evidence. Earlier DEBUG occurrences remain distinct from the last because the musl main-program loop visits each DEBUG record. The checked native startup outcomes here cover AArch64 glibc only. [glibc canonical row election and scalar updates](https://github.com/bminor/glibc/blob/ef321e23c20eebc6d6fb4044425c00e6df27b05f/elf/get-dynamic-info.h#L43-L108) · [glibc read-only policy](https://github.com/bminor/glibc/blob/ef321e23c20eebc6d6fb4044425c00e6df27b05f/sysdeps/generic/ldsodefs.h#L72-L89) · [musl startup](https://git.musl-libc.org/cgit/musl/tree/ldso/dynlink.c?h=v1.2.5)

## Which changes matter

| Watched original → proposed operand on writable AArch64 PIE | glibc original → earlier output | Selected result |
|---|---|---|
| STRTAB or SYMTAB leaves the word | 61 → 60 | Refuses |
| STRTAB or SYMTAB enters the word | 60 → 61 | Refuses |
| Stationary STRTAB or SYMTAB | 61 → 61, with each process's own bias | Publishes |
| Unrelated numeric word | 60 → 60 | Publishes |
| PLTGOT → STRTAB with the same operand | 61 → 61, same expression | Publishes |
| PLTGOT → STRTAB with unequal operands in the same page | 61 → 61, same measured high word at equal bias | Refuses |
| Earlier PLTGOT → last PLTGOT, same tag and value at watched position | 60 → 61 | Refuses |
| Zero-length RELA table, operand zero / nonzero | 60 → 60 / 61 → 60 | Publishes / refuses |
| Zero-length REL, operand zero or nonzero | 60 → 60 | Publishes |
| Zero-length RELR, operand zero or nonzero | 61 → 60 | Refuses |

The same-page unequal case bounds applicability: two distinct full operands can give identical upper 32 bits for all admissible page-aligned biases. The rule uses full symbolic word equality. A dynamically linked non-PIE control built with `-no-pie -Wl,--no-as-needed -lc` also retained its measured zero bias and 60 → 60 on all four STRTAB/SYMTAB moves. The selected checker’s broader bias assumption refuses those four. It does not derive fixed zero bias from the executable's program-header geometry. [All 34 PIE outcomes](outcomes.txt)

The earlier executable accepted all 34 requests. The selected executable refused eight witnessed changes and the one same-page conservative case. It published the other 25 outputs byte-identically, including the 17 read-only cases. Every refused existing destination retained its sentinel. Independent raw row decoding checks the entire ordered semantic result and retained first NULL operand 0x5a5a. The file writer's old and new native SHA-256 values were `747a83358938c92bbc199f4bcec8c161d1701be2e43fbe222edefbab3f6fe727` and `3c27603227b5b4597e6ec71eb48f02244e9e7a63ff76edef1af7f73f9c17975e`. These measurements concern `9287511d5` before the independent interpreter-placement refactor.

## Cost and replay

The complete ordinary editor plus the original DEBUG source proof grows from 2,534 to 2,569 physical lines, of which Dynamic grows from 1,102 to 1,137. The existing DEBUG proof source stays unchanged. Regression coverage adds one 156-line module and two lines in the suite driver. A reverse scan retaining state per direction took one more product line; a no-observer early return using whole-area writable permission took two more. Neither justified a different choice on the measured no-reader files. In twelve alternating complete ordinary invocations on one CPU, at 32, 4,096 and 16,384 added active numeric rows the old medians were 1.93, 8.36 and 28.63 ms; selected medians were 1.86, 8.32 and 28.06 ms. The reverse scan gave 1.86, 8.30 and 28.16 ms, and the no-observer variant gave 1.93, 8.21 and 27.74 ms. Outputs matched in every run. Full versioned deletion, initialized objects, prefix insertion, debugger permissions and four-format wire controls also passed.

From the checkout, use the two built executables on native little-endian AArch64 Linux with glibc. The standalone replay regenerates every original, executes it, publishes through the previous ordinary command and optionally verifies the corrected public command alongside it. The suite invokes the same module with an independently computed complete comparison file. Lean 4.29.1 on PATH is required for the separate source theorem replay.

```sh
python3 editor/tests/startup_words.py /path/to/97205c503/patchelf --candidate /path/to/9287511d5/patchelf
python3 research/compact-editor/debug-source/replay.py --product 9287511d5 --editor /path/to/9287511d5/patchelf
```
