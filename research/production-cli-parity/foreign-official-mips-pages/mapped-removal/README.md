# Stable deletion across independently mapped MIPS DYNAMIC tables

On a runnable MIPS32 little-endian executable, the linked NEEDED entries read `[foo.so, libc.so.6]` and the loader reads `[libfoo.so, libc.so.6, foo.so]`. Removing `libfoo.so` should preserve the first list and yield `[libc.so.6, foo.so]` in the second. Both names find the same library in this fixture. Production 68a28ee6 computes those results. The edited guest returns 46. A control whose only provider name is the one explicitly removed exits 127 with an undefined symbol, as expected. Its debugger row still denotes the same address. [Five independent normal-command controls](../../mips-runtime-debug/referent-selection/normal-68a28.json)

The executable action is the stable ordered filter `keptDynamicStrings`, applied separately to every selected role. It retains duplicate unselected occurrences and interleaving. The physical print reader remains its own consumer. Production 5a9d5f6e already expresses this action at publication. It accepts a byte-identical answer when an unrelated mapped path disagrees with the section path. It also succeeds on a genuine section-only dependency removal. Its existing writer declines the reciprocal mapped-only removal. [Paired controls](../../mips-runtime-debug/referent-selection/remove_roles.py)

The additional 68a28ee6 realization covers deletion requests in the isolated foreign dependency/path branch. If the ordinary candidate fails its mapped observation, the alternative elects the linked table and the Linux/glibc runtime tables and pools from the original bytes. Each table keeps or drops rows using its own text. The existing compactor moves retained rows stably, rebases a moved MIPS slot-relative debugger word, copies this table's original terminator, and clears the vacated slots. The existing finite byte-assignment licensing accepts compatible shared bytes, protects section data, header/table reads and all elected pools, and refuses conflicting assignments. The alternative requires a contiguous file origin for each actual table prefix and pool. This includes a rounded page prefix outside its LOAD's declared file span. The normal reached publication reruns its existing cache gate and checks the selected roles on the bytes about to be published. [Production source](../../../../lean/Patchelf/Elf/MipsRuntime.lean), [public caller](../../../../lean/Patchelf/CLI/Flags.lean)

The illustrative output and actual production output differ only at an unused terminator value in the successful redundant-provider case. Byte identity with an independently chosen residual encoding exceeds these observations. The complete production Lean import-source count for Patchelf.Main changes from 90 modules and 26,258 physical lines to 90 and 26,307. Nonblank lines increase from 23,518 to 23,563. The measurement follows project imports from the actual entry point and excludes SDK/external source. The full tracked Lean inventory grows by the same 49 physical lines. The existing relative-word kernel proof compiles on both source trees. That theorem covers the selected relative displacement. Source feasibility of every newly reached publication gate remains open. Both little- and big-endian original MIPS scripts and the i386 large-page script were rerun on both exact binaries. [Source counts and controls](receipt.json), [cross-target replay](../joined-5e3/README.md)

## What the reader identifies

The debugger/string projection equates an absent PT_DYNAMIC and a present table containing only STRTAB, STRSZ and NULL. The two real static programs in the [generator](presence.py) share code which explicitly reads the second mapped program-header type and reports its own observation as its exit status. The absent program returns 7, the present program returns 8. Their production role projections agree for both origins at all five compatible page sizes. A real `--set-os-abi linux` edit changes byte 7 on each program, and preserves each original exit. This distinguishes application inspection of the header from the requested string/debugger observation. Neither example establishes an edit-induced change of presence. The mapped compactor licenses the original header and all elected PHT byte ranges. For the separate case where an edit gains a valid page geometry, the publisher evaluates the extra world's writability even though only source contexts have a prior debugger value. [Independent page-world controls](../../mips-debug-page-backing/added-page/README.md)

To reproduce the presence pair, assemble and link [presence.s](presence.s) using little-endian MIPS GNU binutils, then use the recorded 5a9d5f6e release as the editor.

```sh
mipsel-linux-gnu-as -o presence.o presence.s
mipsel-linux-gnu-ld -o presence presence.o
python3 presence.py presence fresh-inputs
for name in absent present; do
    file="fresh-inputs/$name"
    "$editor" --set-os-abi linux --output "$file.edited" "$file"
    readelf -dW "$file"
    qemu-mipsel-static "$file"
    qemu-mipsel-static "$file.edited"
done
```

The complete final native link for 68a28ee6 produced SHA-256 `90c98c4876f056d62988df7f2122d4e669bc558a45a34dd892785d80dd84fa5b`. An earlier capture sampled an executable while its final link was still pending. The final independent replay checked the completed executable digest before and after running every case. [Corrected evidence](../../mips-runtime-debug/referent-selection/normal-68a28.json)

The [independent frozen-editor comparison](root-guests.json) repeats two inputs with both 5a9d5f6e and 68a28ee6. When the removed dependency was the only provider of foo, the edited guest exits 127. When the other spelling remains an effective provider, it exits 46. In both cases the predecessor refuses without changing the destination. The source-useful public theorem for this allocator remains open.
