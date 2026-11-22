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
