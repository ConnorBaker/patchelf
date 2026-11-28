# Which DYNAMIC table does the application read?

On the archived GNU/Linux MIPSel ET_EXEC, the program's compiled `_DYNAMIC` address is 0x40021c. The first DEBUG row seen there can differ from the first DEBUG row reached through the file's current PT_DYNAMIC. The table below reports the actual interpreter and a live private `foo` → `bar` call under lazy and immediate binding. The program returns the compiled DEBUG ordinal plus one, zero for absence, and adds 64 if the original byte at VA 0x400298 changed from 124. A separate read checks the GNU ABI note byte at 0x400214 using the effective page mapping. [Linked code](debug-compiled-root.S) · [Fresh readers and execution](debug-compiled-root.py)

| Published file | Elected DEBUG ordinal | Compiled DEBUG ordinal | Original byte / ABI byte | Exit |
|---|---:|---:|---:|---:|
| Original, DEBUG removed | absent | absent | 124 / 2 | 0 |
| Ordinary tail placement, elected base 0x4007d8 | 0 | absent | 124 / 2 | 0 |
| Fixed base, original byte read but unregistered | 0 | 0 | 16 / 2 | 65 |
| Tail output, also append DEBUG at the original stop | 0 | 27 | 124 / 2 | 28 |
| Tail output, also replace the first original NEEDED with DEBUG | 0 | 0 | 124 / 2 | 1 |
| Pinned upstream, `--no-clobber-old-sections --add-debug-tag` | 0 | absent | 0 / 0 | 64 |

The fixed constructor refuses when the original byte is additionally registered as an absolute one-byte object. Its accepted neighbor has identical instructions. Requiring the **complete prepended sequence at the compiled address** puts the absolute MIPS debugger target 0x420010 in the operand of row 15. Its low byte, 16, occupies precisely 0x400298. That sequence cannot retain 124 there. If the application asks only for DEBUG presence, filling the original terminator suffices. Asking for ordinal zero is also feasible if the application relinquishes the original first dependency. That row named `libfoo.so`. The currently elected table still retains that dependency and both calls succeed. These comparisons qualify the actual demand that determines the placement. [Original row semantics](debug-rows.md) · [Fixed constructor](fixed-debug.md)

Preserving every byte read through the original table address would preserve its original answer, absence. Both alternative writes to that table change it. The ordinary broader `--no-clobber-old-sections` invocation on this input refused. Pinned C++ accepted the option and mapped the compiled VA to different file bytes. The option skips the explicit old-section fill in the C++ writer. Its successful exit does not establish a read at the old VA. [Upstream implementation](https://github.com/NixOS/patchelf/blob/2b4b49d36b62690860414dd127f567be4f1f3208/src/patchelf.cc#L710-L726)

On all four successful edited representatives above other than the explicit upstream no-clobber control, the broader following `--replace-needed libfoo.so libmoo.so` preserved each distinct compiled result. Pinned upstream's rename succeeded and each guest returned 64 after it, including on the fixed output that had previously returned 65. The original byte and ABI byte became 0 and 0 on that file, or 19 and 167 on the three tail representatives. Fresh dependency reads gave `libmoo.so` and `libc.so.6` in that order. The concatenated GNU note packets matched the original. All four renamed programs exited 127 without the renamed provider and called both DSOs with its symlink restored. The selected fixed editor's own following rename on the fixed output refused. [Public command checks](debug-compiled-root.py)

Run the following from this directory. The driver obtains the archived ELF and libraries from the repository, removes its active DEBUG as in the original comparison, and uses GNU as/ld (tested with binutils 2.42). It exports the executable's existing local `_DYNAMIC` symbol only in the linker's symbol input. GNU ld resolves the object file's `R_MIPS_HI16` and `R_MIPS_LO16` references against that ELF and places the observer at its actual installed VA, 0x4005ac. The first three instructions of the original 108-byte main initialize the global pointer and stack. The linked replacement body uses the original GOT call to foo. The harness removes all temporary files. [Source package](../../production-cli-parity/foreign-official-mips-pages/version-filename-origin/README.md) · [Tail native](debug-tail.md) · [Guest components](README.md)

```sh
python3 debug-compiled-root.py --tail "$broader" --fixed "$fixed" \
  --upstream "$pinned" --binutils "$cross_bin_directory" \
  --qemu "$qemu_mipsel" --sysroot "$mipsel_sysroot"
```

The ordinary broader executable had SHA-256 `7894e62cfc226fd4bbad58ca0f91adc421b3003c72dde7f7cd19a0d5fbf0c341`. The fixed candidate had `035302d0df3a347eb652bc0dd1cbfebfaf04c2856ad25b92c5ed45e7ad338b3b`. The source calling both DSOs and enrolling the original byte had SHA-256 `9425a540ed2c2e24a45670361be1181a0af1e0ec46eeceb9414606cdefb5169a`.
