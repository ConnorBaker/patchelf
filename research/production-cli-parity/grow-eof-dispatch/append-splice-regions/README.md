# Disjoint splice regions after appending stale sections

Product commit `cd55abd41c3e98618b3afc46ff57cdbd7facac28` replaces the bodies of three proofs in `Patchelf.Elf.GrowEOF` on `d62ccfb8340c707c3b70cc4eee433797d0c2e59d`. It removes 429 physical and 432 nonblank lines. The three public theorem signatures are textually identical, including the defaulted `sharedTable` parameter. The encoder still invokes the same public dispatcher theorem. This change composes with the earlier output-dispatch and section-read sharing.

## What the fold already proves

For each section, `PlaceFold.placeFold_placement` gives the original offset and encoded size or a range inside the append window. An interval disjoint from every original section and outside that window therefore stays clear of every output section, with the existing exceptions for SHT_NULL and SHT_NOBITS. The new private `appendedSplices` applies this fact to the ELF header, program table and section table. It takes output section-to-section disjointness from the same ordered fold's `placeFold_pairDisjoint`.

The branch-specific obligations still come from the actual writer. The main-body branch retains the original PHT range. Adding a program header in place uses `canAddFreshPtLoad` for the larger range. When the PHT relocates, its beginning is beyond every original file-backed section and the new section window starts after the PHT. The last argument covers both values of `sharedTable`. Each branch discharges its obligations under the original hypotheses.

## Measured source and compiled consumers

Counts below use complete files and include proofs. All existing imports remain in place. The encoder closure includes the seven additional modules that reach its `prepLayoutForEncodeWith_produces_spliceRegionsDisjoint` theorem.

| Source scope | Modules | Original physical / nonblank | Revised physical / nonblank |
| --- | ---: | ---: | ---: |
| GrowEOF | 1 | 3,987 / 3,666 | 3,558 / 3,234 |
| GrowEOF import closure | 13 | 11,306 / 10,177 | 10,877 / 9,745 |
| Encoder import closure | 20 | 13,511 / 12,166 | 13,082 / 11,734 |
| Tracked Lean files under lean/Patchelf | 117 | 35,505 / 32,000 | 35,076 / 31,568 |
| All tracked Lean files under lean/ | 122 | 35,649 / 32,129 | 35,220 / 31,697 |

The product diff adds 76 and removes 505 lines. The three new private declarations live in the existing module. No dependencies, executable declarations or test exceptions were added.

On Lean 4.29.1, the 12 common ancestors were rebuilt from source once, both GrowEOF variants were compiled over that same closure, and the seven additional encoder modules were compiled against the revised GrowEOF. Both GrowEOF kernels and the resulting Encoder kernel passed. The eight GrowEOF signatures audited here and the encoder theorem use the same three standard axioms. The compiler-resolved graph has 28 project edges through GrowEOF and 47 through Encoder. The 213,384-byte GrowEOF runtime IR is byte-identical, SHA-256 `39a1d414e24a932c40ad369678dcfe5403fd774b790e49efc87a988f51ed4121`. Its private proof artifact shrinks from 2,668,208 to 2,322,160 bytes. These measurements cover the pure production modules. Native linking and suite results are tracked separately.

## Reproduce

From this repository with the two pinned Git commits available, run:

```sh
python3 research/production-cli-parity/grow-eof-dispatch/append-splice-regions/replay.py --sdk /path/to/lean-4.29.1-linux_aarch64
```

The runner uses an empty temporary directory, extracts the exact Git sources and checks compiler-resolved import fingerprints before compiling each module. It checks the resulting public module and runtime IR digests, kernel-checks all three roots, and compares the axiom reports in `bindings.json`.
