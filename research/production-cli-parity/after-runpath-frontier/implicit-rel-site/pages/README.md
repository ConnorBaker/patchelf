# A unique nominal addend owner can supply the wrong word

The 5fc065b CLI correctly handles eight ordinary controls, including a path edit that changes only bytes outside the live word and the stored-suffix realization. A 4 KiB page overlay defeats its new i386 addend reader. On an aligned, nominally file-backed word, a normal successful RUNPATH edit changes the invoked function from 35 to 88. Reversing the two file origins makes the same reader refuse an edit that preserves the invoked function. [Inputs and actual probes](Probe.lean) · [Four crossed geometry controls and the eight ordinary controls](results.json)

At virtual 0x51e4 the four-byte R_386_RELATIVE site lies entirely in a writable eight-byte LOAD starting at 0x51e0. Later in program order, a writable one-byte LOAD starts at 0x5200, outside the nominal eight-byte range but inside its 4 KiB page. Both LOADs are page-congruent. The fixture independently chooses whether each file mapping supplies the RUNPATH suffix at 0x1e4 or an equal-valued copy at 0x21e4. All sources start with a valid callback at 0x616161. Both possible target addresses resolve to executable code. [Generator](fixture.py) · [Base callback](../README.md)

| Nominal source for site | Last page mapping | Lean 5fc065b edits xx/aaa to xx/bbb | C 2b4b49d emits and executes |
|---|---|---|---|
| Separate copy | RUNPATH | Accepts, callback **35 → 88** | 88 |
| RUNPATH | Separate copy | Refuses; destination sentinel preserved | **35**, requested path observed |
| RUNPATH | RUNPATH | Refuses; destination sentinel preserved | 88 |
| Separate copy | Separate copy | Accepts, callback stays 35 | 35 |

Each source and emitted output is read afresh. The selected relocation row, initial mapped word, effective RUNPATH and real guest status are captured independently; the 5fc065b Lean source probe additionally reads each accepted nominal word. For the missed conflict its result is identical on both files: offset 8676, length four, value 6381921. The final mapping actually reads the source word at byte 484. Editing the same file offset that RUNPATH uses changes that second virtual mapping's initial value. All four header ranges and their permissions allow the reads and writes in this fixture. [Replay and assertions](replay.py) · [QEMU 8.2.2 main-image mapping order and page starts](https://github.com/qemu/qemu/blob/v8.2.2/linux-user/elfload.c#L3217-L3254) · [glibc i386 relative read-modify-write](https://github.com/bminor/glibc/blob/glibc-2.39/sysdeps/i386/dl-machine.h#L408-L415)

This main-image result uses qemu-i386 and the actual guest glibc interpreter on a 4 KiB host. The earlier DSO cache investigation used glibc's DSO mapper on Linux. Both experiments distinguish nominal ownership from the bytes supplied by the last page mapping. A replacement for the source resource can reuse the ordered page interpretation for each consulted byte, including zero-fill and protection, combined with the class-specific relocation transition. Equal initial bytes are enough for the matched pure relative operation even if file origins differ. When publication rewrites bytes, that equality must follow in each elected world. An agreeing source word in two places alone proves no such frame. [Ordered writes and mixed file/BSS](../ordered/README.md)

## Reproduce

First generate the four source variants with the [parent replay](../replay.py). Its output scratch directory contains base-alias, base-separate, spare-alias and spare-separate. Use the pinned 5fc065b Lean project and executable, SDK 4.29.1, and the same C and guest tools. The runner creates a new directory under OUT.

```sh
python3 replay.py --base "$FIX/base-alias" --spare "$FIX/spare-alias" --base-separate "$FIX/base-separate" --spare-separate "$FIX/spare-separate" --lean "$PATCHELF_5FC" --upstream "$UPSTREAM" --qemu "$QEMU_I386" --guest "$I386_PREFIX" --lake "$LAKE" --project "$PROJECT_5FC/lean" --out "$OUT"
```
