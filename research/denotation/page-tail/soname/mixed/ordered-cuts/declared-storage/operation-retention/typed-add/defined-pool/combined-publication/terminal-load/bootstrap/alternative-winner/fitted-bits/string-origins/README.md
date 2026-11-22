# Which occurrence supplies the relocated package?

A package asks to set its library search path while retaining its two versioned calls. The calls return 35 and 99 with the packaged provider. A second provider returns 71 and 113. When that provider is on the environment search path, the requested RUNPATH should select it and the requested RPATH should still select the packaged provider. The test moves the entire package after editing, opens its DSO in a new process, calls both functions, and inspects the opened object's live DYNAMIC with glibc's `dlinfo(RTLD_DI_LINKMAP)`. [Replay](upstream.py) · [glibc link-map interface](https://sourceware.org/glibc/manual/latest/html_node/Dynamic-Linker-Introspection.html)

## Two equal names and two DYNAMIC readers

The sources have an old 86-byte path at string index 69. A standalone `libhiapi.so` is at 31. The same name is a suffix of the old path at 144. The requested 82-byte path changes the bytes at 144. Reading a name and deciding which original bytes may be overwritten ask different questions. The ELF ABI explicitly permits equal strings at different indices and references to substrings. The positional fact used here follows from the actual Lean string reader. Given a NUL immediately before the old path, another successfully read string intersects the old path's closed byte window exactly when its index lies in that window and both end at the same NUL. This holds also for nonzero indices at an empty string. [ELF string tables](https://gabi.xinuos.com/elf/04-strtab.html) · [Lean theorem on the actual lookup](../role-index/Overlap.lean)

The first experiment varied only the section-linked NEEDED row at file offset 0x20008. That left the loader's NEEDED row at 0x30008 unchanged. The corrected test varies both independently in two versioned ELF inputs, with different section links on their version tables. Every original gives the expected pair of function results under both search environments. glibc itself reports the second of the two original indices. GNU readelf supplies a separate check on the section's requested tag, spelling and NEEDED name. [Source construction and live reads](upstream.py) · [Lean's independent election from ten mapped views](../role-index/roles.txt)

| Original NEEDED indices, section / mapped page | Revised ordinary Lean SET and FORCE | Upstream master on the same inputs |
| --- | --- | --- |
| 31 / 31 | Fits in 196,977 bytes. Both modes select the expected provider. | Fits. FORCE writes RPATH in the section. glibc still reads RUNPATH and picks the alternate provider. |
| 144 / 31 | Uses the previous larger layout. Both modes select the expected provider. | glibc exits 127 while setting up the GNU hash table. |
| 31 / 144 | Uses the previous larger layout. Both modes select the expected provider. | The in-place edit makes glibc request a library named `qqqqqqq`. Opening the package fails. |
| 144 / 144 | Uses the previous larger layout. Both modes select the expected provider. | glibc exits 127 while setting up the GNU hash table. |

The larger files are 262,545 bytes in the canonical fixture and 243,797 in the matching-link fixture. The selected and held Lean native editors, and the unmodified research VM, use those larger layouts even at 31 / 31. All four Lean configurations preserve the tested provider behavior. Only the revised VM realizes it in the original space at 31 / 31. Upstream returns zero and passes the section check in all 16 versioned commands. These are source-specific constructed package regressions. The test also includes two 2,049-byte GNU executables where glibc's SONAME registration and the entry's exit bit are independently measurable. Their retained SONAME alone cannot establish the exit status. [All outputs, diagnostics, loads, source and result hashes](results.json.gz) · [Actual ordinary slot comparison and scope](../role-index/README.md) · [Pinned upstream shared-string logic](https://github.com/NixOS/patchelf/blob/2b4b49d36b62690860414dd127f567be4f1f3208/src/patchelf.cc#L1899-L1945)

## Reproduce

Use AArch64 Linux, a native C compiler, GNU readelf, Python 3, zstd and the three SHA-256-checked editors in the driver's `PINS`. For the two additional VM configurations, use Lean 4.29.1 and the original and rebuilt libraries described by the role-index replay. The recorded host used a 4 KiB page, glibc 2.39, GCC 13.3.0 and GNU binutils 2.42. Each run creates and removes its own directory. It compares real package behavior after moving that directory. The reported link map belongs to each successfully opened output. The Python process records the actual loader error on failed opens. [VM source and authenticated rebuild](../role-index/replay.py)

```sh
python3 upstream.py "$upstream_editor" "$selected_editor_zst" "$held_editor_zst" \
  --lean "$lean_4_29_1" --stock "$original_vm_lib" --indexed "$indexed_vm_lib" > run.json
gzip -dc results.json.gz | cmp - run.json
```

The receipt has 80 versioned edit records, eight originals and 20 executable edits. The positional theorem justifies a source condition on overlapping dynamic strings. Proving that the whole ordinary command succeeds from original-file conditions still requires the remaining readers and write effects. The insertion, program execution, provider and Nix observations each constrain their own consumers. [Other retained byte reads](../nix-reference/README.md) · [SONAME and symbol-index counterexample](../soname-slot/README.md)

## When another name starts before the path

Removing the zero before `/original/long` makes the path an interior string. At SONAME index 8 the loaded alias is `sampled`. At index 16 it is `libsample.so!/original/long`. The program still returns bit 3 of the byte at VA 0x400157. A fixed edit retaining that bit publishes successfully in 2,049 bytes when the alias is separate. The same edit shortens the enclosing SONAME to `libsample.so!x`. glibc loses the old alias and Lean refuses publication. Length and index checks that consider only names starting *inside* the path would miss the enclosing reader. [Generator and client](interior.py) · [Originals, edits and public outcomes](interior.json)

A different placement satisfies the enclosing source. Here is how the observations determine it.

1. Moving the path into upstream's extended pool leaves the original alias available, but the entry reads 90 and exits 1. Setting only the retained bit to its original value changes 90 to 82 and restores exit 0.
2. The exported `_start` object reads 96 bytes beginning in the value word of DYNAMIC row 7. The word was 44, the original pool size. The new path has index 44. Of the nine positions for the path among the ordered nonpath rows, only position 7 restores the whole object. glibc now reads the two original exported payloads and the original alias. The Lean publisher still refuses.
3. The selected declared-object reader also includes the *section index of the symbol table*. Restoring just that index, with its references, lets the publisher accept the 66,353-byte file. Restoring only the two defining sections' indices still refuses. Conversely, restoring that object reading and leaving the entry bit untouched produces a published ELF that exits 1. The program's independent read matters even after the ordinary checks all pass. The declared triples appear in `initialObjectsAt` and their comparison in `retainObjectValues` (`git show 92d3438f4:lean/Patchelf/Elf/MappedPathSet.lean`, lines 206–237). [Rebuild the actual selected reader](../role-index/selected-public/rebind.py) · [Actual publisher used](Prepare.lean) · [All distinguishing results](interior.json)

The final accepted file is a supplied witness. The ordinary selected command still refuses the enclosing source, and this example assumes a particular upstream layout on which to solve the payload constraints. It establishes feasibility and identifies which observations constrain this layout. A general package request can say which object or behavior must survive without fixing the ordinal that the current declared-object reader returns.

Run `interior.py UPSTREAM SELECTED --indexed LIB --main MAIN --lean LEAN` with the selected-base indexed VM and a one-line `MAIN` importing `Patchelf.Main`. Compare its stdout with `interior.json`. A release build of the unmodified selected editor supplies the native control. [Selected source and VM rebuild](../role-index/selected-public/README.md)
