# Lean ELF

The [design findings](../LEAN-ELF.md) connect the original branch sources with the consumer readings, checked laws and package counterexamples used here.

The library models an ELF file through the answers its consumers obtain. A dependency edit constrains names chosen through the section and loader string tables. A retained symbol or a relocation can additionally constrain the bytes that store an operand. The finite solver computes consistent assignments to shared bytes on a supplied layout. Growing the string table also requires choosing where those bytes will be read. In a GNU-linked library, a C function reads the low byte of the program header’s LOAD size through a relocated pointer. The selected growth constructor computes an aligned table position that retains its original value, 88. The growth law reopens the output and compares its enrolled readings using the original string table’s virtual address and bound. A pointer into that original table can still expose a full C string after the table moves. [Placement and source guarantees](../LEAN-ELF.md#current-design-decisions) · [Solver](ElfTheory/Coordinates.lean) · [Dependency-name construction](ElfTheory/NeededPool.lean) · [Whole-file operation](ElfTheory/TableReplacement.lean)

The broader command can rename an ELF32 MIPS dependency. The selected implementation admits an ELF64 version record whose section link and loader pointer choose different string tables. On a shared `vn_file` word, changing the loader’s `libold.so` to `box` can require keeping the section’s independent `red`. Its source theorem establishes when the selected constructor can satisfy both readings on a fixed layout. The ordinary broader version reader currently requires a common table link. [MIPS package](https://github.com/ConnorBaker/patchelf/blob/3d1d69001/research/compact-editor/mips-linkage/debug-compiled-root.md) · [Versioned package](https://github.com/ConnorBaker/patchelf/blob/3d1d69001/research/denotation/tests/growth/linked-owner-source.md) · [Source theorem](ElfTheory/VersionEdit.lean)

In the broader editor the same index search assigns dynamic and static names. It tests the encoded word and its terminated spelling against already reserved bytes. A package’s loader reads `x` for both its dependency and its search path. The named table reads `oldred` and its suffix `red`. Replacing `oldred` with `box` can move both indices while keeping the path readings, a live exported byte and the provider found at `x/x`. The same test also follows two successive replacements that change the running provider from 31 to 79 and back. [Constructor](../editor/Editor/Dynamic.lean) · [Package test](tests/named_dependency.py)

A reader may choose its next byte range from an earlier answer, as when a symbol names a string table through its section link. The same Lean definition evaluates those reads and records the ranges they used. Agreement on those ranges preserves the answer of that query. When a query captures a directory or pointer selected earlier, re-elect that root on the output too. For an edit, compatible requests on shared coordinates determine an executable assignment. The file theorem must still establish a suitable layout and show that the ordinary command can publish it. [Reader locality](../editor/Editor/AreaQuery.lean) · [Two unchanged traces with different freshly elected operands](https://github.com/ConnorBaker/patchelf/blob/3d1d69001/research/denotation/package-binding/startup-phase.md#what-does-the-unchanged-query-trace-certify) · [Shared coordinates](ElfTheory/Coordinates.lean) · [Original conditions for replacement](ElfTheory/Replacement.lean)

The observation includes the consumer, its environment and the time of the read. On an AArch64 executable, adding RUNPATH changed the interpreter name registered by glibc from empty to `puts` while the program still printed `Hello world`. One extra zero in the placement preserved the registered name. A Nix store-path reference can likewise survive a successful loader lookup or disappear while that lookup still succeeds. These cases specify which answers an edit should preserve and leave the choice of placement to the constructor. [Mapped interpreter and alternate placement](https://github.com/ConnorBaker/patchelf/blob/3d1d69001/research/denotation/formats/dynamic-interpreter-wire.md#can-the-registered-name-end-outside-the-physical-file) · [Store registration and live SONAME lookup](https://github.com/ConnorBaker/patchelf/blob/3d1d69001/theory/tests/nix_rpath_refs.py#L41-L119)

A symbol can select a particular dependency occurrence by its ordinal. Two occurrences of `libold.so` can have different loading flags. REMOVE keeps the flag belonging to the symbol’s occurrence and reads it again on the output. A subsequent REMOVE-RPATH and a real provider lookup exercise that association on the file the first command produced. [Bound occurrence](ElfTheory/Removal.lean#L168-L231) · [Source guarantee](ElfTheory/CachedReplacement.lean#L105-L115) · [Package test](tests/removal_binding.py)

Both first-BUILD commands use the same NOTE constructor. Its target gives each original carrier and page mapping an expected byte sequence, including absence of a mapping. It computes physical writes from a placement, then re-elects the directories and mapped bytes. Both `publish_first` theorems identify a carrier whose fresh readings realize the request on success. The broader equation fixes the page mask from the original program directory. For an attached packet, the selected command also proves that sufficient original room and permissions realize the bytes. Existence of a working placement for every supported source remains open. [NOTE reader](../editor/Editor/ResolutionView.lean) · [Requested readings and writes](../editor/Editor/ResolutionRegister.lean) · [Original room theorem](ElfTheory/CacheBuild.lean)

From the repository root, using the Lean version in `theory/lean-toolchain`, build the programs and check their proof libraries.

```sh
(cd theory && lake build && lake env leanchecker --fresh ElfTheory)
(cd theory && lake env lean -DwarningAsError=true tests/AdditionSource.lean)
(cd editor && lake build patchelf && sh proofs/check)
```

On a native little-endian ELF64 GNU/Linux host with Python, GCC, GNU ld and binutils, run the package tests. The comparison uses the checkout's own C++ source. The two research implementations both solve the split-table example. A static filename still spells `red` when its old location is reused for the requested dependency `box`. The general assignment theorem covers supplied storage permissions on a fixed layout. Establishing those permissions and the winning layout from an arbitrary original file remains open.

```sh
python3 -B theory/tests/replacement_command.py
python3 -B theory/tests/named_dependency.py theory/.lake/build/bin/patchelf-theory
python3 -B theory/tests/named_dependency.py --versioned-removal theory/.lake/build/bin/patchelf-theory
python3 -B theory/tests/ordered_removal.py theory/.lake/build/bin/patchelf-theory
python3 -B theory/tests/mixed_path.py theory/.lake/build/bin/patchelf-theory
python3 -B theory/tests/removal_binding.py theory/.lake/build/bin/patchelf-theory
python3 -B theory/tests/named_dependency.py editor/.lake/build/bin/patchelf
python3 -B theory/tests/named_dependency.py --released-name editor/.lake/build/bin/patchelf
```

On native GNU/Linux, pass the two executables to `python3 -B theory/tests/cache_build_id.py editor/.lake/build/bin/patchelf src/patchelf`. The test builds two providers and checks the live GNU build ID, Nix cache descriptor and dependency call through a subsequent upstream SET and BUILD.

For the GNU MIPSel o32 executable from the upstream tests, run `python3 -B theory/tests/mips_removal.py editor/.lake/build/bin/patchelf MIPSEL_MAIN QEMU_MIPSEL GNU_SYSROOT LIBFOO_DIR`. The fixture directory must contain `libfoo.so` and `libbar.so`. The test executes both ordinary removals and checks the original and edited programs at a retained DYNAMIC byte and its neighbor. The archived `source.gz`, `libfoo.gz` and `libbar.gz` are the tested executable and libraries. [Pinned fixture files](https://github.com/ConnorBaker/patchelf/tree/3d1d69001/research/production-cli-parity/foreign-official-mips-pages/version-filename-origin)

On GNU/Linux with GNU objcopy, `python3 -B theory/tests/copy_admission.py editor/.lake/build/bin/patchelf src/patchelf` checks explicit output against the upstream executable on a split-debug file and on a running ELF with a damaged section directory.

On Linux with glibc and a native ELF64 little-endian C compiler, `python3 -B theory/tests/interpreter_identity.py editor/.lake/build/bin/patchelf` checks a repeated interpreter SET. The command prints the configured name, Linux opens a private loader symlink, and the guest queries glibc’s registered name before and after a stack edit.

On AArch64 Linux with glibc and GNU ld.bfd, `python3 -B theory/tests/first_path_extent.py theory/.lake/build/bin/patchelf-theory` checks first RUNPATH and dependency replacement while a running program reads a byte of its LOAD size. It exercises both binding modes and withdraws the renamed provider. On the same host, `python3 -B theory/tests/relative_dependency.py theory/.lake/build/bin/patchelf-theory` exercises a GNU-linked library’s volatile pointer through two renames. It also changes an existing RUNPATH in both orders while a C function rereads its original suffix through the terminating NUL. A third set of private providers distinguishes the two path choices. The preceding selected executable `4db2648a719e` failed when growth preceded resident reuse. Pinned upstream’s default clobber also changes the original C string on the dependency fixture. [Compared commands](../LEAN-ELF.md#current-design-decisions)

On AArch64 Linux with glibc and GNU ld.bfd, `python3 -B theory/tests/exported_dynamic.py editor/.lake/build/bin/patchelf` checks an exported byte across DEBUG and ADD-NEEDED. Each ordinary invocation is also exercised with `--print-needed`.

For an installation containing Conda's zstd and libzstd, `python3 -B theory/tests/conda_zstd.py --prefix "$CONDA_PREFIX"` edits a private copy, moves it and checks compression, decompression and provider withdrawal.
