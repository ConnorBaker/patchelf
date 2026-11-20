# Shared old spelling and longer stored replacement

Two i386 sources discriminate the eligibility of a string scrub from that of a DYNAMIC value-word update. Both derive from the [two-provider page-shadow fixture](../mapped-runpath/generate.py). The provider named by the original RUNPATH returns 35. The alternative provider returns 88.

| Input | Source fact | Actual c98260a1 result | One-word realization |
| --- | --- | --- | --- |
| Linked static symbol | SHT_SYMTAB.sh_link selects the DYNAMIC string pool. Static symbol 7 has st_name 21 and decodes to `$ORIGIN/a`. The other seven static names are absent. | Refuses `shared symbol name` | Change the RUNPATH index from 21 to 31. Both pools already contain `$ORIGIN/b`. The surviving symbol still decodes to `$ORIGIN/a`. |
| Longer stored path | Both source pools already contain `$ORIGIN/b/`, one byte longer than the active `$ORIGIN/a`. Both source pool extents include the trailing slash and NUL. | Refuses `path replacement requires allocation` | The same index change selects the existing longer text. |

Each product refusal leaves an existing destination untouched. In each independently constructed candidate, the sole changed byte is file offset 16224. The script checks that this coordinate lies outside the entire original symbol table, both string pools and the elected section headers, then reinterprets all eight `st_name` values through the numeric section link in each file. The complete static and dynamic symbol listings from `readelf -sW` also agree. The source guest returns 35 and the candidate returns 88. For the linked-static-symbol case, both the actual section and runtime string readers give the original NEEDED `libchoice.so` and the selected RUNPATH before and after. This is a finite constructive counterexample to requiring the string-rewrite footprint for an index-only realization. It gives no general theorem about unobserved consumers or arbitrary word overlaps. [Checks and hashes](receipt.json)

A separate one-byte mutation changes the later LOAD’s pool at file offset 20509 from `a` to `b`. The normal command still prints `$ORIGIN/a` while the runtime now decodes `$ORIGIN/b` and the guest returns 88. A printing command that reads a named section and a write postcondition observed by the loader answer different questions.

The replay consumes the original fixture generator's output directory, including the two providers. Supply the generator's assembler, linker and their host libraries as described in that package. The default replay mode checks the source-specific refusal and the independent index candidate. The alternative mode `--expect index` checks whether another production binary delivers those exact index-only bytes on both sources. The generator and this experiment operate in fresh directories.

```sh
python3 ../mapped-runpath/generate.py --as "$AS" --ld "$LD" --host-libs "$HOST_LIBS" --out "$FRESH_FIXTURES"
python3 replay.py --fixture "$FRESH_FIXTURES" --cli "$PATCHELF" --qemu "$QEMU_I386" --sysroot "$I386_SYSROOT" --out "$FRESH_CASES"
```
