# Reading a typed row from the actual encoded table

Production commit `1c4cea1f9ff19bd8cc63bf40550ac7f4cbe756fe` replaces seven proof bodies in `ByteRoundtrip.lean` on `35d369e2`. It removes 187 physical and 189 nonblank lines. The public statements, imports, encoder, parser and their interfaces remain identical. The aggregate proof still reaches the actual normalized encode-to-parse theorem in `OpAdapterPreservation` and its remove-RPATH and remove-needed clients.

## Why the repeated bounds disappear

Each caller already proves that the extracted table window is the complete encoding of a fixed-width array. Taking byte lengths gives the entire encoded length. A selected row proves the array is nonempty. Positive record width then rules out a clipped extract and gives the physical end bound. Multiplying the row's successor bound by the same width bounds its own window. The private `decodeTableRow` can now apply the existing decoder's slice theorem, `ByteArray.extract_extract_window`, and `writeArray_uniform_extract_at_index` directly.

The proof applies to 56-byte program headers, 64-byte section headers, 16-byte DYNAMIC rows and 24-byte symbols, as well as the three public standalone row-index lemmas. Each caller still uses its own decoder and field roundtrip. DYNAMIC still stops at the first DT_NULL and needs the original terminator hypotheses for full array recovery. Section-header size representability and program-header numeric field bounds remain public premises. An empty array has no selected ordinal. A zero-width writer would allow an empty extract past EOF to equal a nonempty array's encoding, so positive width matters to this inference about support. All four actual formats already have positive width.

The existing `ByteWidth` interface proves that writing what was read reproduces source bytes. Here the source byte-window equality is already established and the goal is to recover a typed value. The existing per-decoder slice and typed roundtrip theorems supply this direction while respecting their distinct field hypotheses. The source adds two private proof declarations and no runtime representation or Mathlib import.

## Measurement and verification

| Source scope | Modules | Original physical / nonblank | Revised physical / nonblank |
| --- | ---: | ---: | ---: |
| ByteRoundtrip | 1 | 2,691 / 2,534 | 2,504 / 2,345 |
| ByteRoundtrip import closure | 25 | 16,244 / 14,685 | 16,057 / 14,496 |
| OpAdapterPreservation import closure | 41 | 19,198 / 17,229 | 19,011 / 17,040 |
| Tracked files under lean/Patchelf | 117 | 35,154 / 31,640 | 34,967 / 31,451 |
| All tracked Lean files under lean/ | 122 | 35,298 / 31,769 | 35,111 / 31,580 |

The single-file diff adds 67 lines and removes 254. The strict Lean 4.29.1 build uses one 41-module clean parent and recompiles the two affected modules in that caller's source graph. The two closures have 65 and 105 actual project import edges, respectively. The seven changed theorems, the public encode/parse theorem, and three adapter theorems have identical axiom reports. The DYNAMIC controls return one row with an early null, two with the terminal null in the second position, and zero for a zero row budget. The ByteRoundtrip private proof artifact shrinks from 2,749,320 to 2,619,344 bytes. The 13,920-byte executable IR is byte-identical (SHA-256 `6463000a1cce759a20768c0a49e451c16a4211015f9482f53ba317438e779f56`). The public module artifacts of both modules also match. The private proof artifacts are source-specific, and the adapter was rebuilt even though the imported public artifact matched.

## Clean replay

Run `python3 replay.py --sdk /path/to/lean-4.29.1-linux_aarch64` from this directory with both pinned commits available in Git. The replay uses no prepared product artifacts. It checks every project source and direct compiler-selected input, four generated facets per module, both kernels on each source, and the axiom and DYNAMIC results. Whole-product linkage and suite runs belong to the separate native evidence.
