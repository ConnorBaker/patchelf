# Fitting a path and changing its mode in the original file

With a competing library on LD_LIBRARY_PATH, the AArch64 input loads answer 71 under RUNPATH. Requesting RPATH makes the application search its own providers first, where the answer is 35. A second independently versioned call returns 99 in both environments. The old path also contains a real Nix store hash. The independent package scanner should lose that reference when the new path fits and no other reader uses it. These observations concern a constructed shared library. [Source generator](page.py) · [Store path](store.py) · [Competing provider](provider.c) · [Version definitions](versions)

| Forced SET on the marked input | Native calls | Old store hash present | Hole marker copies | EOF marker copies |
|---|---|---|---|---|
| Original | 71, 99 | yes | 1 | 1 |
| C++ 2b4b49d | 71, 99 | no | 1 | 1 |
| Lean d18b3f3f | 35, 99 | yes | 1 | 1 |
| Lean 5d45c4f0 ordinary interpreter | 35, 99 | no | 1 | 1 |

The section header and PT_DYNAMIC agree on the file offset and VA. A later one-byte PT_LOAD elects a different page of the original file. The two mode words start at 0x20010 and 0x30010. Changing the named word alone leaves 71. Changing just the page-selected word produces 35 while the named view still has RUNPATH. Both interventions pass the ELF validator. A separate input with an explicit section/program declaration mismatch is callable, but its five ordinary requests refuse and preserve the destination sentinel. [Independent page and nominal split interventions](observations.json.gz) · [Explicitly split declarations](split.py)

Product 5d45c4f0 computes its pool patch and both selected mode words from the original request and elected resources. The license keeps the rest of each role’s own DYNAMIC and the other enrolled reads. An exported byte can coincide with either end of a mode word. At the low byte, removing the object reading from the license permits an output that changes the native value 29 to 15. At the adjacent high byte, both requests retain zero. The lower equation proves word emission and agreement at each enrolled read. The equation applies to the research helper. The normal product and its publication checks were separately executed. [Kernel-checked source and ablation](Mode.lean) · [Earlier tag-owner control](../README.md)

The first integration changed both mode words, but the outer trailer restoration interpreted the changed mapped word as a displaced application interval and appended 65,568 bytes. On the marked input, d18's combined OSABI/SET and print/SET both duplicate the unrelated hole marker. The corrected ordinary 5d45 output retains that marker at offset 0x26000 and the second marker at true EOF. RUNPATH, RPATH, OSABI plus RPATH, and print-needed plus RPATH all keep their intended provider. Each repeated command reproduces the same whole file. The 40 prior fitting cases, eight canonical compound commands, six pool-object cases and eight tag-object cases agree exactly with d18's output hashes, status, diagnostics and guest. [Actual three-editor transcripts and prior failure](observations.json.gz) · [Marker placement and actual scanner invocation](markers.py)

For replay, generate the parent's SOURCES from its pinned AArch64 source. Use its agreed-00.so (SHA-256 b2921fe05f75b7d08908ebc70664635a1ff0c6cb45d3f670155b4a097e4705c7). Create a fresh directory FIXTURE with providers and old symlinked to the corresponding absolute SOURCES directories, and a subdirectory alternate. Run the following from this directory with absolute FIXTURE, SOURCES, EDITOR, SCANNER and OUT. SCANNER is the independent nix::scanForReferences executable documented in the parent evidence. OUT must be fresh. [Original source construction](../../sources.py) · [Earlier controls](../README.md)

```sh
cc -fPIC -shared provider.c -Wl,--version-script=versions -Wl,-soname,libhiapi.so -o "$FIXTURE/alternate/libhiapi.so"
python3 page.py "$SOURCES/agreed-00.so" "$FIXTURE/nominal-agrees.so"
python3 store.py "$FIXTURE"
python3 markers.py "$FIXTURE" "$EDITOR" "$SCANNER" "$OUT"
```
