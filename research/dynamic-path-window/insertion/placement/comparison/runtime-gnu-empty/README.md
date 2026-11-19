# An empty GNU bucket as a runtime observation

For an ELF64 table with one Bloom word and one bucket, a zero bucket makes this object's GNU candidate list empty for every name and eligibility context. The Bloom test can itself yield an empty result. If it passes, the unique bucket is the next lookup step and zero ends the search. glibc first touches a chain inside the nonzero-bucket branch. The pinned loader source file has SHA-256 `6ca755ea3b59e1939eebbaf7797a953b365b5c326b5ed032e287fb3413751f6b`. [glibc `do_lookup_x`, lines 408–438](https://github.com/bminor/glibc/blob/04e750e75b73957cf1c791535a3f4319534a52fc/elf/dl-lookup.c#L408-L438)

`RuntimeEmptyGNU.observe` starts from bytes. It uses the existing AArch64 EXEC/DYN header reader, ordered program-table reader, bounded PT_DYNAMIC reader, unique DT_GNU_HASH selector and file-backed LOAD mapper. The mapping covers 28 contiguous bytes. Its two physical word reads cover the 16-byte header and the four-byte bucket at offset 24. The value of the intervening Bloom word is irrelevant to this proof. Reading four header words also fetches symoffset, whose value is unused. The bounded profile checks one bucket, one Bloom word and a shift under 32. A nonzero bucket is referred to a fuller lookup by an explicit error. A heterogeneous table such as the installed `ls` also exits this profile. [Runtime reader and useful theorem](RuntimeEmptyGNU.lean)

`observe_of_reads` takes the actual source header, programs, dynamic rows, tag, backing and the two physical word reads. It proves successful execution and agreement with every completion of the measured dimensions and bucket in the project's existing `SymbolHash.GNU.lookup`. Bloom contents, symbol count, names, chains and version eligibility are free variables. This holds for every query of this object. Provider selection across objects, symbol completeness and full-array preservation require other observations. The full-reader diagnostic feeds the proof to the actual `SelectedHash.gnuQuery` context API. Its executable checks both readers on a common admitted file. The independent useful-domain theorem concerns the narrow reader. [Consumer comparison and nonzero counterexample](EmptyGNUComparison.lean)

## Countercontrols

The checked run on the installed `true`, `apt` and `bluetooth-sendto` returned empty candidates. Their original all-zero Bloom words allow glibc to skip even the bucket. These installed files exercise common acceptance. The full reader asks for 49, 54 and 126 chain words respectively, computing this count from the symbol table size and GNU symoffset. It can read past the 28-byte SHT_GNU_HASH into adjacent storage on those files. [Executable cases](controls.json)

The distinguishing ELF comes from the unmodified installed `true`. The generator copies a new 28-byte table to the aligned file end, updates DT_GNU_HASH and its section header, and extends the last LOAD to end at precisely the last hash byte. Its single all-ones Bloom word forces every glibc lookup through the bucket. With zero there, the projected reader succeeds. The full reader's own source image, DYNSYM selection and hash-header read succeed before its `gnuGeometry` rejects the chain extent. With the bucket set to one, the narrow reader refuses, and the formal comparison supplies a completion that returns slot one. The generated ELF serves as a reader fixture and was never executed. [Generator and checked commands](replay.py)

## Costs and replay

The executable observation and its proofs occupy 53 physical source lines. The standalone CLI cone contains 20 project modules and 2,626 physical lines. The broader existing `SelectedHash` cone contains 46 modules and 6,344 lines. The joint project cone including the actual full-reader diagnostic contains 50 modules and 6,458 lines. This package adds four Lean files with 114 physical and 100 nonblank lines. The broader reader remains in its callers. The cost catalogue includes imports and erased proofs. The separate Python replay script contributes 90 physical lines. [Source costs, exact hashes and checked bindings](source-cost.json)

Use the consistent 313-module canonical parent recorded by the useful-insertion comparison, Lean 4.36.0-rc2 SDK `b35cb10cf2ced51a2fd1880cfdbf75c71ab7a35a` and mathlib `25af27fb7047bced697eba2c9c7932584be12c21`. The script validates every consumed parent artifact hash, rebuilds the four additional modules in a fresh directory and then executes the controls. It accepts an alternate directory containing the three exact installed fixtures and the out-of-profile `ls`. It compares source hashes and actual outcomes with the frozen results. [Parent reconstruction](../useful-public-insertion/README.md) and [replay](replay.py)

```sh
python3 replay.py --parent-imports /path/to/consistent/olean \
  --lake /path/to/pinned/bin/lake --mathlib /path/to/pinned/mathlib \
  --system /usr/bin
```
