# Two x86 layout assertions and their actual loader obligations

On production `62f0da2`, both upstream layout scripts still fail their original assertions. This review does not relabel those verdicts. It isolates a coordinate policy from the loader and edit behavior that policy was intended to protect. No emitter or test was changed. The pinned source is upstream `2b4b49d`; the exact command, QEMU, strip, fixture and output hashes are in [the summary](summary.json) and [complete observations](results.json.gz).

| Original assertion | Classification | Actual challenge on the same latest executable |
| --- | --- | --- |
| `executable-page-growth`: the first LOAD must move down exactly 4096 bytes after an 800-byte search path | A regression of upstream's chosen header-LOAD allocation and one-extra-page budget. ELF does not require this particular coordinate. | C moves it down 4096; Lean leaves it fixed. Both original edited fixtures execute and return 46. A separately linked full-RELRO image makes a consequential permission difference visible, below. |
| `strip-gap-rewrite`: first two LOAD address-minus-offset values must differ after the initial growth and strip | The script explicitly calls this a guard ensuring its intended split-mapping input was produced. It is not a requirement for every correct first writer. | Feed C's actual first output through strip, then use Lean for the second growth. Unequal biases are present at both 8 KiB and 64 KiB. Both regrowths execute and return 46. All eight C→C, C→Lean, Lean→C and Lean→Lean combinations pass. |

The mixed-writer test is important: merely continuing the original Lean-produced file would miss the strip script's intended precondition. At 8 KiB the actual stripped first two biases are 4186112 and 4190208; at 64 KiB they are 4128768 and 4190208. Lean then accepts requests of 1600 and 16000 bytes respectively. The values are recorded as regression evidence, not prescribed coordinates.

## A real permission difference

`permission-observer.c` is a normal dynamically linked x86-64 non-PIE executable built with GNU ld full RELRO. It obtains the actual PHT from `getauxval(AT_PHDR)`, elects PT_DYNAMIC and PT_GNU_RELRO, and attempts same-value volatile writes with SIGSEGV recovery. It also checks text writability. This is an executable loader observation, not inference from section flags alone.

| File | DYNAMIC VA | In declared RELRO | Write after relocation | Text writable / WX LOAD |
| --- | ---: | --- | --- | --- |
| Source | `0x403dc0` | yes | faults | no / no |
| C after requested 800-byte RUNPATH | `0x3ff8a0` | no | succeeds | no / no |
| Lean after the same request | `0x403dc0` | yes | faults | no / no |

C moves DYNAMIC into its new writable header LOAD while retaining the old RELRO interval `[0x403db0,0x404000)`. The source and Lean output retain the read-only post-relocation dynamic table. This is a bounded protection difference, not a universal claim about C or every GNU_RELRO layout. It shows why forcing C's first-LOAD address is not a neutral semantic fix. The actual QEMU 8.2.2 Linux-user run uses the pinned glibc 2.39 sysroot; it is not native x86 or an ASLR-completeness result. The original scripts are explicitly ET_EXEC/non-PIE examples.

The replay additionally checks thirteen final images: source executable LOAD bytes remain mapped at the same virtual addresses; entry is executable-backed; the complete PHT has a single file-backed LOAD and matching PT_PHDR descriptor; LOAD bounds, ascending virtual order and 4 KiB congruence hold. These finite checks do not establish all loader behavior.

## Architecture decision

Retain the current alternative placement for this tested family. No coordinate-forcing production patch is justified by these two assertions. Keep their red exact-script verdicts and add the actual split-bias input as a semantic regression case. A placement-independent emitter obligation should derive backing for the full PHT and every retained role, preserve required code/data observations, reserve enough physical file room independently of virtual gaps, and preserve the elected page permissions at the phase where a consumer observes them. This can admit either allocation without requiring a common LOAD bias. General proof and wider source usefulness remain separate obligations.

Primary sources: [pinned page-growth test](https://github.com/NixOS/patchelf/blob/2b4b49d36b62690860414dd127f567be4f1f3208/tests/executable-page-growth.sh), [pinned strip test](https://github.com/NixOS/patchelf/blob/2b4b49d36b62690860414dd127f567be4f1f3208/tests/strip-gap-rewrite.sh), and [upstream rewriteSectionsExecutable](https://github.com/NixOS/patchelf/blob/2b4b49d36b62690860414dd127f567be4f1f3208/src/patchelf.cc). Its code separates physical file growth from the virtual reserved-page budget. [gABI program loading](https://gabi.xinuos.com/elf/07-pheader.html) specifies LOAD ordering, file/memory sizes and alignment congruence, not a required one-page header decrement. [glibc 2.39 RELRO protection](https://github.com/bminor/glibc/blob/glibc-2.39/elf/dl-reloc.c) applies the page-rounded protection interval. [Linux6.15 ELF loading](https://github.com/torvalds/linux/blob/v6.15/fs/binfmt_elf.c) and [QEMU 8.2.2 loading](https://github.com/qemu/qemu/blob/v8.2.2/linux-user/elfload.c) remain distinct source implementations.

## Reproduce

Use the pinned existing upstream x86 fixture directory, reference C and candidate binaries, cross GNU strip, QEMU and glibc sysroot. Build the independent observer with the matching cross toolchain; the source/package hashes are in [source-pins.json](source-pins.json). `CC_FLAGS` supplies any toolchain-specific sysroot and `-B` paths.

```sh
"$CC" $CC_FLAGS -no-pie -Wl,-z,relro,-z,now permission-observer.c -o "$OBSERVER"
python3 replay.py --candidate "$LEAN_EXE" --reference "$C_EXE" \
  --qemu "$QEMU" --guest-sysroot "$GUEST_SYSROOT" --strip "$STRIP" \
  --fixtures "$FIXTURES" --observer "$OBSERVER" --host-libs "$HOST_LIBS" \
  --output "$NEW_OUTPUT"
```

The portable replay was exercised from explicit arguments. It preserves fixture hashes and emits fresh files only. It runs these targeted controls, not a duplicate whole suite. Both source scripts remain byte-exact in the upstream repository; no copied or rewritten script is claimed as an official pass.
