# Replaying the nine host skips on a2ff2ebd

The AArch64 suite ran 74 upstream scripts at `2b4b49d3` and recorded 65 passes and nine skips for Lean `a2ff2ebd`. The foreign replays below keep those statuses intact. The receipt pins both editing executables, each upstream script, the foreign inputs and the measured output. [Native suite](../printed-runpath-a2ff2ebd/README.md) · [Machine-readable evidence](receipt.json.gz)

| Native skip | Reason at the source | Separate replay on both editors |
|---|---|---|
| remove-rld-map-rel | AArch64 input lacks the MIPS relative tag | Unmodified script passed on real MIPS input, both directly and with userspace dispatch. |
| set-rpath-rel-map | Same missing tag | Unmodified script passed under MIPS userspace dispatch. Both emitted guests printed `Result is 46`. |
| large-page-dynamic | Native build produced ELF64 | Unmodified script passed under i386 userspace dispatch. Both edited 2 MiB-aligned ELF32 executables printed `Hello World`. |
| executable-header-rewrite, executable-page-growth, header-load-pht-growth, strip-gap-rewrite | Each script requires Linux and literal `x86_64` from uname | Four scoped x86 guest replays passed per editor, including GNU strip and another edit at both 8 and 64 KiB. [Cross replay](../replay-x86-layout.py) |
| short-first-segment | Requires Linux and literal `amd64` from uname | Both editors applied all three edits to the original decompressed ELF. Reads found the 4096-byte path, its 8193-byte concatenation and the added dependency. The guest loader could not resolve libtiff.so.6 on the original. Full package loading remains unverified. |
| verdef-relocate | The available default, bfd and gold runs left .gnu.version_d in place | The script reported that no version-definition relocation occurred. This cut supplied no displaced-section witness through that test. |

## What the MIPS loader reads

The runtime table contains a displacement from the address of its own eight-byte dynamic entry. On the original MIPS main, relative and absolute entries select 0x420010, also named by .rld_map. After removing the earlier libfoo.so dependency, both editors moved the relative entry from index 14 to 13 and increased its displacement by 8. The target stayed at 0x420010. The original script conditionally omits path removal when its main lacks a path. Starting separately from main-no-pie-rpath exercised it. Both removal requests moved index 15 to 14 and retained the target. Dependency removal is a structural check. The path-removed guest ran with the original provider directory. [Upstream removal assertion](https://github.com/NixOS/patchelf/blob/2b4b49d36b62690860414dd127f567be4f1f3208/tests/remove-rld-map-rel.sh)

After target objcopy removed the named .rld_map, the original program still executed. Following the test's long search-path change, the C editor chose a zero displacement to the slot itself at 0x3f0290, while Lean's entry still selected 0x420010. Both addresses are in writable LOADs on these outputs and the absolute entry in both still selected 0x420010. Both guests found the actual foo and bar libraries under the test's installed paths and returned 46. An actual debugger read was outside this run. The C fallback is explicit in the source. [Exact request](https://github.com/NixOS/patchelf/blob/2b4b49d36b62690860414dd127f567be4f1f3208/tests/set-rpath-rel-map.sh) · [Upstream fallback](https://github.com/NixOS/patchelf/blob/2b4b49d36b62690860414dd127f567be4f1f3208/src/patchelf.cc#L1451-L1483)

## Replay

Build the upstream targets for mipsel-linux-gnu and i686-linux-gnu. Each isolated build needs tests/main, tests/libfoo.so and tests/libbar.so for MIPS or tests/large-page and the libraries for i386. Install each candidate at the build's src/patchelf, then run the original scripts under native sh with PRoot dispatch of foreign execve. The host uname was Linux aarch64. No kernel binfmt handler was installed. [Cross build recipe](../foreign-architectures.md#replay) · [Test fixture source](https://github.com/NixOS/patchelf/blob/2b4b49d36b62690860414dd127f567be4f1f3208/tests/Makefile.am) · [PRoot source used](https://github.com/proot-me/proot/tree/25dc6a3134891f98a79f57ce1c2c1b23ff15cad1)

```sh
for test in remove-rld-map-rel set-rpath-rel-map; do
  env -i PATH="$MIPS_TARGET_TOOLS:/usr/bin:/bin" HOME="$WORK" LC_ALL=C \
    QEMU_LD_PREFIX="$MIPS_GUEST_ROOT" "$PROOT" -q "$QEMU_MIPSEL_STATIC" \
    -w "$MIPS_BUILD/tests" "$UPSTREAM/tests/$test.sh" || exit $?
done
env -i PATH=/usr/bin:/bin HOME="$WORK" LC_ALL=C \
  QEMU_LD_PREFIX="$I386_GUEST_ROOT" "$PROOT" -q "$QEMU_I386_STATIC" \
  -w "$I386_BUILD/tests" "$UPSTREAM/tests/large-page-dynamic.sh"
```

For privately extracted MIPS binutils, the wrappers for target readelf, objdump and objcopy called the native dynamic loader with an explicit --library-path to their host-side libraries. Without those libraries the original scripts can emit misleading skip messages. Without foreign exec dispatch the MIPS removal script passed, while both exact set scripts reached their guest launch and failed on exec format. Each pair of emitted files compared byte-for-byte equal across the two launch environments. The receipt records those outcomes separately.
