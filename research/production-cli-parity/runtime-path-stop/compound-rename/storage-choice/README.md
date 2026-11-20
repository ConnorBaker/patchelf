# A copied symbol table changes the current rename goal

Two AArch64 shared objects declare the same symbol table and string pool at the same virtual addresses. Their file contents differ in one program-header byte. It selects which of two identical pages backs the final LOAD. The entire linked and mapped symbol-name interpretation is equal across both sources. On the host, the same exported function `stub` returns 42 in each.

The eff4ee60 executable specification assigns different meanings to `stub → swap`. For shared backing it requires `swap` in the linked and mapped tables. For copied backing it requires `swap` in the linked table and `stub` in the mapped tables. This holds across five registered page sizes and both DYNAMIC elections. The probe calls the actual parser, rename operation and request interpreter. It prints the entire name observations. [Probe](Probe.lean) · [Exact output](observed.txt).

Both inputs admit the same requested rename and RUNPATH removal. After the actual ordinary removal, changing the four bytes of the shared string leaves the old ordinal pointing at the new name. On each emitted file the path is absent, `dlsym("swap")` finds a function returning 42, and lookup of `stub` fails. This is a constructive witness for these single-bucket SysV objects. General GNU hash lookup and other live string consumers impose additional obligations. [Native replay](replay.py).

Use logical table/ordinal association and source symbol meaning to designate the edit. Test the resulting request for invariance under copying, and test whether the writer can realize it separately. The hit on an unrelated spelling in the earlier shadow case still requires preservation. This pair distinguishes origin from designation. It does not uniquely determine the correct designation for all ELF files. [Other compound controls](../README.md).

To replay on native AArch64 with GNU binutils, set LEAN_PATH to the built eff4ee60 project and Cli libraries. Run `python3 replay.py /absolute/path/to/patchelf /absolute/path/to/lean EMPTY_DIRECTORY` with the corresponding Lean 4.29.1 SDK.
