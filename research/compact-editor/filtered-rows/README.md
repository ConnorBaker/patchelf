# Stable DYNAMIC removal and debugger writes

The normal `--remove-rpath` command at `68c8ed6f4` could preserve the on-disk value of a declared object and change its value after glibc initialized the executable. On a GNU-linked PIE, the code loads a fixed, exported eight-byte object. Both files contain zero at that address. Moving the effective DT_DEBUG value onto it changes the program's exit from 60 to 61. Moving the slot off the object changes 61 to 60. The former `shiftable` predicate inspected relocation targets and LOAD aliases but omitted this runtime write. The ordinary named-operand and initialized-object checks both succeeded.

Revision `97205c503` computes the ordered survivors from the original numeric entries and names, preserving the positional flag's association with its immediate successor. Its ELF-class and byte-order encoder emits the survivors, the original first NULL including its value, and zeroes the vacated rows up to the original terminator. Later dormant bytes and string-pool storage stay in place. Addition and deletion use the same observer permission. It pairs ordered original and proposed DEBUG operand positions by occurrence. A moved old position must be free of enrolled observers. A new position also needs the selected writable backing in every admitted page world. A stationary occurrence needs no new write permission. For duplicate tags this is conservative over readers selecting individual occurrences. [Implementation and public removal proofs](../../../editor/Editor/Dynamic.lean) · [Source proof for DEBUG insertion](../../../editor/Editor/DynamicPrefixProof.lean)

| Original fixed-address observation | Earlier ordinary removal | Selected ordinary removal |
|---|---|---|
| A zero-valued word gains the loader's write | Publishes, 60 → 61 | Refuses before overwriting the destination |
| A zero-valued word loses that write | Publishes, 61 → 60 | Refuses before overwriting the destination |
| Both images contain a DEBUG tag at the watched row, but the last of two moves there | Publishes, 60 → 61 | Refuses |
| The selected DEBUG row stays at the watched address; RUNPATH follows it | Publishes, 61 → 61 | Publishes, 61 → 61 |
| The watched word is three rows away | Publishes, 60 → 60 | Publishes, 60 → 60 |

The neighbor also retains a nonzero terminal operand of 0x5a5a. With a position-relative MIPS DYNAMIC tag, both editors refuse the changed operation. The earlier versioned-package deletion suite exercises repeated NEEDEDs, positional flags, relocation to a retained operand, print/compound options, deletion repeated on the result and a loaded versioned provider. Its original checks pass on the replacement; the original declared-object refusal diagnostics pass as well. [Temporal GNU controls](../../../editor/tests/debug_permissions.py) · [Versioned package](../../../editor/tests/deletion.py) · [Declared objects](../../../editor/tests/dynamic_objects.py)

The source and output table reads, ordered numeric operands and repeat byte identity were checked on all four ELF class/endianness combinations. The committed tests also use both deletion commands on four GNU AArch64 ABI encodings. Independent Clang/LLD cases yielded three additional positive removals on i386, ARM big-endian and AArch64 big-endian, with 0x5a5a at the first NULL. PPC64 remained outside its supported relocation ABI. These are wire checks; the temporal execution above used native glibc. `remove_repeat` still proves the reissued operation returns the whole original result file under the stated cache policy. The generalized geometric theorem retains the previous `Header.directory` reader, whose editing profile restricts success to ELF64 little-endian. [Four-format source controls](../../../editor/tests/foreign_formats.py)

## Additional LOAD authority

A second one-byte LOAD at a different virtual address can expose the same physical storage. With a requested insertion at the start of DYNAMIC, the previous writer admitted all four source cases below. The replacement admits equal observations and refuses a change to the declared alias. This explicitly strengthens prepend's source profile. It can exclude a successful package load whose actual code never consults that declared byte.

| Extra LOAD shelters | Earlier source → output byte | Selected outcome |
|---|---:|---|
| First active tag | 245 → 29 | Refuses |
| Equal adjacent byte | 0 → 0 | Publishes |
| Nonzero first dormant row consumed by insertion | 165 → 0 | Refuses |
| Following dormant row | 165 → 165 | Publishes |

A separate later LOAD starts one byte past the writable original extent but its 4 KiB mapping covers the DYNAMIC page. A mapping from the original file page permits ordinary removal. Replacing it with a distinct, initially identical file page preserves the original executable's exit of 60; the old writer accepts an edit to the named page while leaving the loader's selected backing untouched. The shared check declines that case. The six outcomes were reproduced with the independent integrated AArch64 executable, SHA-256 `747a83358938c92bbc199f4bcec8c161d1701be2e43fbe222edefbab3f6fe727`. [Reproducer](aliases.py)

## Complete cost and timing

The matched change removes the raw 16-byte cell/payload writer, its fixed-width size/directory proof and `Image.shiftable`. It retains the shared width-aware directory proof, the independent fresh output/name/object checks and the existing public DEBUG source statement. Dynamic falls from 1,098 to 1,094 physical lines and the DEBUG proof stays at 164. Main, its ordinary dependencies and C output plus the public proof fall from 2,530 to 2,526 lines. The independent PHT-placement change adds eight lines to the integrated total of 2,534. Regression tests add 37 lines. The geometric helper's API now takes the ordered kept words and original terminal value directly. The prior helper's index-typed writer is retired.

Alternating nine complete native deletion commands per variant on one AArch64 CPU gave medians of 3.33 → 3.42 ms on 32 added numeric records, 10.33 → 12.95 ms at 4,096 and 21.42 → 35.50 ms at 16,384. Complete output bytes matched in all runs. A second nine-pair run with the integrated executable under heavier concurrent host activity gave 18.19 → 12.01, 25.74 → 29.25 and 46.17 → 85.88 ms. The new path re-encodes retained records and consults the shared protected-memory reader. A trial reusing the already selected source image for that reader gained about 17% on the 16,384-record case in a separate matched run but grew the maintained Dynamic to 1,101 lines. The selected ordinary route keeps the smaller implementation. These stress files do not quantify typical installed packages.

Run the following from the checkout with the original and new AArch64 native executables and GNU compiler available. The executable comparison creates its own fixtures and checks the source bytes and refused destination. Pass `--timings` to repeat all three complete-command measurements on that host. The second command reconstructs the pinned public proof with Lean 4.29.1 and matches the file outputs for its seven original controls.

```sh
python3 research/compact-editor/filtered-rows/aliases.py /path/to/upstream-patchelf /path/to/68c8ed6f4-patchelf /path/to/97205c503-patchelf
python3 research/compact-editor/debug-source/replay.py --product 97205c503 --editor /path/to/97205c503-patchelf
```
