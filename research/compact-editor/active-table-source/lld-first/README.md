# Versioned packages and their first RUNPATH

The ordinary CLI has two independent requirements. It must read the version requirements to move a package's existing RUNPATH. Adding the first RUNPATH also needs a DYNAMIC entry and storage for its spelling. A two-by-two experiment varied an existing path and a versioned private import independently. [Package matrix](package/README.md)

LLD placed two Verneed headers at offsets 0 and 16 with auxiliaries at 32, 48 and 64. Each header has separate links to its auxiliaries and to the next header. The old reader used the latter to bound the former. LLD's writer and glibc's reader independently give the interpretation of the two links. [LLD 22.1.8 writer](https://github.com/llvm/llvm-project/blob/llvmorg-22.1.8/lld/ELF/SyntheticSections.cpp#L3843-L3869) · [glibc reader](https://github.com/bminor/glibc/blob/glibc-2.39/elf/dl-version.c#L207-L249)

The first candidate follows both chains inside the section and checks disjoint record intervals. It costs four ordinary Lean lines. With an existing RUNPATH, the edited executable moved from Ubuntu zlib to Nix zlib 1.3.2 and decompressed the expected payload through `uncompress2@ZLIB_1.2.9`. Withdrawing the library gave exit 127. First RUNPATH insertion still refuses. The source-order alternative preserves the physical read trace of each prior successful version query and its original error when both alternatives refuse. It adds 15 ordinary lines. [Package results](package/version-only.json) · [Matched packaging profiles](version-release/README.md) · [Kernel-checked query comparison](version-law/README.md)

GNU version definitions supplied a counterexample to requiring every physical record to be disjoint. Two version definitions can refer to the exact same auxiliary record for their parent ALPHA_1. The six-line alternative accepts this shared Verdaux cell and rejects partial overlap. Independent versioned calls returned 11, 22 and 33 through both a RUNPATH and a SONAME edit. [Reader change](version-count/shared-aux.patch) · [GNU parent and neighboring-field tests](version-count/parents.py)

## Build and use the compared CLI

The six-line candidate runs at `editor/.lake/build/bin/patchelf-versioned` on the tested AArch64 host. Its SHA-256 is `0387d0b558d7cbe801139e43447b1f805d505750f35d6a527e297d84cffe6c0d`. The ordinary command has 4,185 Lean lines, or 7,308 with registered proofs and 7,571 including direct package support. Its installed-zlib and four path/import comparisons reproduce the four-line candidate's results. The +6 candidate, +4 reference and upstream each gave 47 passes and one skip on fixed PATH and 48 passes with zsh on the same 48 ordinary packaging scripts. [Typed-candidate profile](version-release/typed/ordinary.json.gz)

The one-pass readers can change diagnostics on malformed inputs. The new reader admits exact shared definition auxiliaries within its visit budget. Five definitions referencing the same four parents give 40 visits in 312 bytes. Adding eight unreferenced bytes changes the edit from refusal to success. GNU readelf reports the same twenty parent relations on both inputs and all nine versioned functions run. [Independent package and both command forms](version-law/shared-suffix.py) [Tested files and providers](typed-package.json) · [Parser](version-count/shared-aux.patch)

To build from the pinned sources, put the editor's Lean SDK on PATH and run the following from the repository root. The builder checks the resulting source, builds the ordinary CLI and removes its temporary archive. The selected release has a separate native and 63-script fixed-PATH ledger. [Builder](build-version-reader) · [Release ledger](../../../../editor/tests/upstream-suite.json)

```sh
research/compact-editor/active-table-source/lld-first/build-version-reader ./patchelf-versioned
```

## Source conditions for first insertion

The original strict table returns 26 distinct tags including its terminating NULL. If all original tags remain and RUNPATH was absent, at least 27 whole cells are necessary regardless of order or operand values. This follows from Lean's list cardinality lemma applied to the ordinary reader. [Capacity theorem](eligibility/Capacity.lean)

On the exact upstream file, one construction uses the original initializer word as the string index for RUNPATH. The original initializer subscription and the debugger slot then both have the required values. Applying the production string lookup gives a minimum pool size of 2,165,038 bytes for this choice. Preserving just the low byte in a new suffix requires 558 bytes. An earlier duplicate of the requested path can win the public string search and defeat the full-word condition. The full-word output grows from 7,296 to 2,430,662 bytes. It runs the versioned function, returns 42 and keeps the debugger slot read-only. An original finalizer-slot subscriber still sees a change. The upstream script skips this output because the version-definition section stays in place. The prepared-file constructor has its own measured behavior and proof scope. [Actual fixture and neighboring indices](readers/README.md) · [Necessary and sufficient string-pool bounds](law/README.md)

A separate executable locates DYNAMIC through its compiled reference to `_DYNAMIC` and through the program headers from AT_PHDR. Before first SET, both readers agree. After upstream SET the active table yields the new path while the compiled reference still yields an empty path, and the program exits 1. With an existing RUNPATH both readers see the replacement and execution succeeds. Checking the ELF symbol value or the public file printer alone would miss the stale consumer. [Compiled reader](linked-reader.c) · [Native results](linked-reader.json) · [Reproducer](linked-reader.py)
