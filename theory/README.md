# Lean ELF

The [design findings](../LEAN-ELF.md) connect the original branch sources with the consumer readings, checked laws and package counterexamples used here.

The library models an ELF file through the answers its consumers obtain. A dependency edit constrains names chosen through the section and loader string tables. A retained symbol or a relocation can additionally constrain the bytes that store an operand. The finite solver computes consistent assignments to shared bytes. Its existence theorem assumes a specified writable region and retained readings. [Solver](ElfTheory/Coordinates.lean) · [Dependency-name construction](ElfTheory/NeededPool.lean) · [Whole-file operation](ElfTheory/TableReplacement.lean)

The broader command implements more upstream options. The selected command has stronger publication guarantees on qualified inputs, including an append to an existing RUNPATH. The reconstructed sources expose both for comparison. A dependency can resolve to the requested provider while a subsequent print reads a different name. The regression follows a static filename through its own section link while two successive dependency edits switch the running provider from 31 to 79 and back to 31. [Append theorem](ElfTheory/FirstPathPublication.lean) · [Split string tables](tests/named_dependency.py) · [Archived design evidence](https://github.com/ConnorBaker/patchelf/tree/3d1d69001aeef7b5675a5deb97daffe8e5bb081c/research)

A reader may choose its next byte range from an earlier answer, as when a symbol names a string table through its section link. The same Lean definition evaluates those reads and records the ranges they used. Agreement on those ranges preserves the answer of that query. When a query captures a directory or pointer selected earlier, re-elect that root on the output too. For an edit, compatible requests on shared coordinates determine an executable assignment. The file theorem must still establish a suitable layout and show that the ordinary command can publish it. [Reader locality](../editor/Editor/AreaQuery.lean) · [Two unchanged traces with different freshly elected operands](https://github.com/ConnorBaker/patchelf/blob/3d1d69001/research/denotation/package-binding/startup-phase.md#what-does-the-unchanged-query-trace-certify) · [Shared coordinates](ElfTheory/Coordinates.lean) · [Original conditions for replacement](ElfTheory/Replacement.lean)

The observation includes the consumer, its environment and the time of the read. On an AArch64 executable, adding RUNPATH changed the interpreter name registered by glibc from empty to `puts` while the program still printed `Hello world`. One extra zero in the placement preserved the registered name. A Nix store-path reference can likewise survive a successful loader lookup or disappear while that lookup still succeeds. These cases specify which answers an edit should preserve and leave the choice of placement to the constructor. [Mapped interpreter and alternate placement](https://github.com/ConnorBaker/patchelf/blob/3d1d69001/research/denotation/formats/dynamic-interpreter-wire.md#can-the-registered-name-end-outside-the-physical-file) · [Store registration and live SONAME lookup](https://github.com/ConnorBaker/patchelf/blob/3d1d69001/theory/tests/nix_rpath_refs.py#L41-L119)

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
python3 -B theory/tests/named_dependency.py editor/.lake/build/bin/patchelf
python3 -B theory/tests/named_dependency.py --released-name editor/.lake/build/bin/patchelf
```

On AArch64 Linux with glibc and GNU ld.bfd, `python3 -B theory/tests/exported_dynamic.py editor/.lake/build/bin/patchelf` checks an exported byte across DEBUG and ADD-NEEDED. Each ordinary invocation is also exercised with `--print-needed`.

For an installation containing Conda's zstd and libzstd, `python3 -B theory/tests/conda_zstd.py --prefix "$CONDA_PREFIX"` edits a private copy, moves it and checks compression, decompression and provider withdrawal.
