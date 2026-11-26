# Operations derived from the meaning of ELF

An ELF file can be a link-editing object, an input to a program loader, or storage for an executing process. The consumers ask different questions. Even the same loader asks different questions before and after relocation. Model a meaning as a family of answers indexed by the consumer, its environment and its phase. An answer may itself be partial or ordered. Dependency declarations have order and multiplicity. Binding an import also depends on a loader scope. [ELF object-file introduction](https://gabi.xinuos.com/elf/01-intro.html) · [Dynamic linking](https://gabi.xinuos.com/elf/08-dynamic.html) · [Prior work on binding in a shared scope](../research/denotation/PackageBinding.lean)

## Deriving an operation

Let `read` interpret a file and `op` be an operation on its meanings. Solve for `out` in `read out = op (read src)`. With a retained reading `keep`, solve for the pair `(op (read src), keep src)`. The solution set can be empty or contain several byte sequences. A computable constructor for that set yields the concrete operation. Its domain and choice of representative are part of the derivation. The generic right-inverse law takes a constructor as input. The concrete inverses below supply one on their stated domains. [Meaning and derivation](ElfTheory/Meaning.lean) · [Design guidance](../../../ExtPackages/denotational-design/reasoning-and-design-guidance.md)

There is also a test for the meaning itself. A concrete operation descends to observational classes exactly when equal input meanings give equal output meanings. Such operations inherit composition. In an actual Ubuntu loader and a Nix loader, two files agreed on five public queries after path removal. A subsequent SET preserved startup in one file and broke it in the other. Those five answers forget which DYNAMIC table bootstrap reads. A theory supporting that continuation must retain the distinction or restrict its domain. [Quotient law](ElfTheory/Meaning.lean) · [Files, executions and replay](../research/denotation/first-runpath/bootstrap/README.md)

## The inverses that compute

* For a direct field, reading selects a coordinate. A constant reading ignores storage. Each demanded constant must equal its own value. All demands on a shared coordinate must agree. These conditions are necessary and sufficient. Set the constrained coordinates and use the original value elsewhere to obtain the unique solution with that frame. Constraints can be pulled back along another fixed coordinate interpretation. The finite-list decision can take quadratic time in the number of demands. [Constructive inverse](ElfTheory/Coordinates.lean)
* A dependent read first obtains a value `a` from a file and uses it to select the next reader on **that same file**. To invert the composition at `b`, take the union, over possible `a`, of the intersection of the two inverse images. Intersection enforces agreement when both readings use the same storage. Finite alternatives and the direct-field inverse make this equation executable when the intermediate family is finitely covered. The alternatives may grow with that family. [Dependent inverse](ElfTheory/Dependent.lean)
* In the ELF identification, OS ABI and ABI version occupy two coordinates. The requests specify desired readings. Their conjunction gives the combined operation. The serializer places those fields once. Retaining the original OS ABI while requesting a different one has no solution. The source condition is a complete 16-byte identification with ELF magic. The result concerns the numeric fields. Which ABI versions a particular operating system supports is a separate interpretation. [Lean fields and emitted-file law](ElfTheory/Ident.lean) · [Independent readelf test](tests/Ident.lean) · [gABI identification](https://gabi.xinuos.com/elf/02-eheader.html#elf-identification)
* A string-table reference denotes a byte string beginning at its index and ending at the first NUL. Its inverse in a fixed pool consists of **all** admissible indices spelling that name, including suffixes and duplicates. Ascending index order chooses a representative. Offset zero has a context-specific interpretation for symbol names. Moving an index and its pool together can preserve the spelling. The reused reader is the actual editor module. [Inverse and shift law](ElfTheory/Indirect.lean) · [Reader](../editor/Editor/StringPool.lean) · [gABI string tables](https://gabi.xinuos.com/elf/04-strtab.html)

Two string-table consumers can constrain the same stored index. Their common representatives are the intersection of their inverse images. Lean proves that using one enumeration respects both readings. The whole-file operation below goes further: the index and the pool bytes it selects belong to the same file being constructed. [Fixed-pool composition](ElfTheory/Reference.lean) · [Joint inverse](ElfTheory/Spelling.lean)

For an existing Linux PT_INTERP, the kernel reads the elected extent, requires its final byte to be NUL, and supplies the pathname up to the first NUL. Solving that reader fixes the new pathname, its delimiter and the last byte. It leaves the intervening slack available to other consumers. A native program read 81 in that slack; zero-padding the whole field made it read 0 while selecting the same interpreter. The public constructor frames the original header and program records, including assignments requested by any second consumer. Lean derives that the emitted file elects the same extent and returns the requested path. Retaining a program-header offset is allowed. The frame also excludes changes to unrelated bytes in a program header which could leave the selected pathname unchanged. Kernel acceptance of the whole ELF and successful opening of the named interpreter add further conditions. [Interpreter inverse](ElfTheory/Interpreter.lean) · [Linux v6.12 reader](https://github.com/torvalds/linux/blob/v6.12/fs/binfmt_elf.c#L868-L917) · [Native comparison](tests/interpreter.py)

## Whole-file dependency replacement

For substitution `s`, interpret the file as two ordered lists: the dependency declarations and the GNU version requirements' provider names. The semantic operation maps `s` over each list. The reader elects PT_DYNAMIC, DT_STRTAB and DT_STRSZ through the program headers and follows the counted DT_VERNEED chain when GNU owner names are requested. The four-byte version-owner index and eight-byte dependency index use the same width-parameterized interpretation. The profile is little-endian ELF64 with unique nominal readable file backing for the elected intervals. [Declaration reader](ElfTheory/NeededRead.lean) · [GNU owner reader](ElfTheory/VersionOwners.lean) · [gABI dynamic entries](https://gabi.xinuos.com/elf/08-dynamic.html)

The inverse combines the word encoding with the bytes spelling its name through the first NUL. Choices for different readers must agree on every shared byte. The caller can supply a writable interval relative to the elected pool and original file-byte offsets to retain. An empty interval keeps the pool intact. Selection computes compatible choices and the emitter applies the resulting assignments. The query records its structural reads, which suffice to re-elect the same routing on the output. The caller supplies neither operand addresses nor nominated string indices. [Word inverse](ElfTheory/Word.lean) · [Construction](ElfTheory/NeededPool.lean) · [Query locality](../editor/Editor/AreaQuery.lean) · [Sparse emitter](ElfTheory/Emit.lean)

For in-bounds elected fields, `source_iff` characterizes exactly when a same-size file can satisfy the requested readings while retaining every byte outside the permitted coordinates. `realizes_iff` proves construction succeeds exactly on that domain. `VersionEdit.realizes` gives both ordered readings on the freshly parsed result, with no premise about successful output. A caller granting a writable pool region must account for independent consumers of those bytes. This construction keeps routing and file size fixed. Search can take exponential time when choices conflict late. [Realizability and frame](ElfTheory/NeededPool.lean) · [Whole-file theorem](ElfTheory/VersionEdit.lean)

On two differently linked packages, the substitution replaced both appearances of a dependency and kept the intervening name. A compiled reader of the first index byte forced a later spelling. For a name absent from the original pool, the same 16-byte interval yielded indices 552, 554 and 555 under three different retained observations. All three files loaded the requested provider. Holding both independent observations together refused the edit. The earlier fitting-only writer is preserved at Git commit `370e49226`. On 28 comparisons the implementations agreed, including exact bytes for 22 successes. [Repeated names and different pool roots](tests/needed_wire.py) · [Pool and index edits](tests/needed_pool_wire.py)

A versioned DSO refuted the dependency list alone as a specification for changing its provider. Updating DT_NEEDED left the old GNU version-owner name and glibc failed before the call. Using the joint reading made Lean and pinned upstream return 79, or 31 with the old provider preloaded. Changing only the installed new library to one exporting the wrong version made loading fail on the identical edited file. [Versioned package and upstream comparison](tests/needed_version.py)

### What the writable interval assumes

The whole-file theorem lets the caller designate pool bytes available for writing. A package's search path may occupy those bytes. On the linked A fixture at revision `c271bc2bb`, I supplied `libx.so` as a copy of the new provider beside the requester and requested `libold.so → libx.so`. The original search path was `$ORIGIN`. The joint constructor produced the requested dependency names on each success. Its other effects depended on the supplied pool interval and retained file offsets. [Fixture](tests/needed_wire.py) · [Constructor](ElfTheory/VersionEdit.lean)

| Eight writable pool bytes starting at | Original bytes retained explicitly | Fresh RUNPATH | Package result |
| --- | --- | --- | --- |
| 72, the start of the live search path | none | `libx.so` | load failed |
| 72 | the initial dollar sign | `$libx.so` | load failed |
| 72 | original path through its NUL | no output | refused |
| 572, in unused space | none | `$ORIGIN` | returned 79 |

Offering one interval `[72,580)` gives the same constructor both the live search path and the previously successful eight bytes at 572. With no retained offsets it emitted `libx.so` as RUNPATH and the load failed. The successful file from the narrower interval is also permitted by this larger interval. This isolates the missing retained reading from a shortage of writable storage.

For replay, use `fixture(work,"A")` from the linked fixture and the driver in [Needed.lean](tests/Needed.lean) with `VersionEdit.replace?` as the entry. Pass `libold.so libx.so`, the start and length, and the optional absolute file offsets. Read back the dynamic tags with `readelf -dW` and call the edited requester's `call()` in a fresh process. The eight-byte window grants permission to change bytes. Independently deriving which search-path meaning survives that permission remains an editor obligation.

## Scope

Full-file validity, arbitrary process equivalence, file growth and derivation of all patchelf operations remain open. The prior [binding comparison](../research/denotation/package-binding/agreement.md) already distinguishes the named provider, version admission and actual symbol definition in a loader scope. The immediate design question is whether a replacement request and the file's own readers suffice to derive both the changed dependency names and retained search path. An existing [split-root fixture](../research/production-cli-parity/after-runpath-frontier/needed-substitution/README.md) tests the same construction where the loader and section reader give one physical index different meanings. [Live plan](../research/current-plan.json)

The theory and proofs occupy 1,347 physical Lean lines, up from 572 before whole-file dependency replacement. The versioned dependency entry reaches 1,018 of those theory lines. It imports another 679 lines from four existing editor modules. The replays occupy 553 lines, and the Lake configuration, toolchain pin and manifest occupy 25. The 8,455-line historical CLI covers a wider set of operations.

## Build and replay

From this directory with the pinned Lean SDK on PATH, run the following commands. The Python replays build native Linux fixtures in temporary directories using the system C compiler and GNU binutils. The version comparison also compiles the pinned upstream C++ revision from the Git repository.

```sh
lake build
lake env lean --run tests/Ident.lean
lake env lean tests/Indirect.lean
lake env lean tests/Spelling.lean
lake env lean tests/SharedSuffix.lean
python3 -B tests/needed_wire.py
python3 -B tests/needed_pool_wire.py
python3 -B tests/needed_version.py
python3 -B tests/interpreter.py
```

Lean supplies the quotient eliminator, ordinary function and Option composition, finite lists and decidable equality. The corresponding Mathlib vocabulary includes `Setoid.ker`, `Quotient.map` and `Function.Semiconj`. The library builds with Lean core and the existing project readers. [Mathlib kernel](https://github.com/leanprover-community/mathlib4/blob/25af27fb7047bced697eba2c9c7932584be12c21/Mathlib/Order/Setoid/Basic.lean) · [Quotient map](https://github.com/leanprover-community/mathlib4/blob/25af27fb7047bced697eba2c9c7932584be12c21/Mathlib/Data/Quot.lean) · [Composition of commuting maps](https://github.com/leanprover-community/mathlib4/blob/25af27fb7047bced697eba2c9c7932584be12c21/Mathlib/Logic/Function/Conjugate.lean)
