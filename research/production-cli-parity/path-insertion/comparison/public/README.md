# Cost of the verified public RUNPATH operation

The final source-qualified production operation and its executable witness consume **56 research modules, 5,894 physical lines**, together with **73 existing Patchelf modules, 25,805 lines**. The public theorem alone consumes 54 research modules and 5,814 lines. The remaining 80 research lines in the witness cone are the stronger retained-segment result and the executable dependent result that exposes it. These are additive proofs and research callers. They retire zero lines of the production writer. [Public theorem](../../validation/typed/NativePublic.lean) · [Retention](../../source-stage/RetainedAtResult.lean) · [Executable result](../../source-stage/CertifiedWitness.lean)

## Which source each result actually consumes

The counts come from resolved compiler dependencies on the independently built production revision `3b5f6f9` and research revision `c4ea4e6`. “Physical” counts every line. “Nonblank” removes whitespace-only lines and includes comments. Each module is counted once per import cone. Production and research are project source. The same two external `Cli` modules add 1,778 physical or 1,604 nonblank lines in each row. SDK source is outside the measures. [Complete module sets and counts](counts.json) · [Compiler-resolved dependencies and source hashes](verified-imports.json)

| Actual root | Production modules / physical | Research modules / physical | Project physical | Project nonblank |
| --- | ---: | ---: | ---: | ---: |
| `Patchelf.Main`, normal production CLI | 70 / 22,876 | 0 / 0 | 22,876 | 20,633 |
| `JointOrdinarySource`, executable source admission | 72 / 25,772 | 44 / 5,042 | 30,814 | 28,002 |
| `NativePublic`, literal-command theorem | 73 / 25,805 | 54 / 5,814 | 31,619 | 28,744 |
| `RetainedAtResult`, elected foreign segment bytes | 69 / 22,843 | 19 / 2,881 | 25,724 | 23,279 |
| `CertifiedWitness`, dependent executable result and retained effect | 73 / 25,805 | 56 / 5,894 | 31,699 | 28,816 |
| Union of those five actual roots | 73 / 25,805 | 56 / 5,894 | 31,699 | 28,816 |

The certificate executes ordinary `setClassPath` once after source admission. `writeExample` is its namespaced IO caller. The replay imports it through two generated Lean lines and separately runs the original command-line binary. Whole-file imports include executable definitions and erased proof terms. These counts establish source maintenance cost. They do not measure runtime, binary size or the instruction count of source admission. [Executable source admission](../../source-stage/JointOrdinarySource.lean) · [Matched normal-executable and witness replay](../../source-stage/certified-replay.md)

## Verification and test support

Of the 60 independently compiled research/verification modules, 56 are in the public union. The four remaining modules are the 22-line `OwnersMain` diagnostic and three generated declaration-audit modules totalling 117 lines. All 60 together contain 6,033 physical and 5,563 nonblank lines. The independent verifier compiled the full inherited production project as well, including nine Patchelf modules outside this public union. It checked 226 actual import-artifact hashes and 37,050 available-artifact bindings with zero mismatches. The binding-audit receipt SHA-256 is `5311d165ffdc8e6ee93899d9ddae64c47d1670dc43034b981eb99b75a94e2855`. [Selected research and verifier-only module sets](counts.json)

A separate repository inventory covers the path-insertion work, its output-action sibling and the inherited production-removal proof directory. Besides the 56 consumed Lean files this inventory contains one other independently compiled Lean file, 26 other Lean files (1,116 lines), 12 Python files (943), seven shell files (135) and two patches (102). It also lists 39 documentation, data or asset files. The inventory includes historical trials and tooling. Its file sets are reported separately from imports. The 62-line certified replay harness is part of the Python count. The generated two-line Lean invocation is ephemeral. [Scope, every path and separate support counts](inventory.json) · [Certified replay](../../source-stage/replay-certified.py)

## Architectural decision

The production proof establishes the actual path operation, both independently selected string views, native validation, elected foreign-segment retention and the literal flag action subject to its source, argument and reached-read conditions. The existing-pool research proof uses a different allocation and runtime reader, and establishes all-input accepted-byte and refusal equivalence to its own predecessor. The latter comparison supports its 42-line saving across migrated clients. It cannot justify subtracting the two implementations' total cones. [Predecessor comparison and complete contracts](../README.md) · [All-input research equivalence](../../../../dynamic-path-window/insertion/placement/comparison/single-source-newtext/sources/FullCompatibility.lean)

Retain this larger production proof as the reference for a future shared executable observation. The shared observation should describe the path and elected referents independently of the two placements. Then prove useful source-success for each realization and exercise both through one caller. The current controls distinguish those obligations. On ordinary apt the two placements produce different bytes satisfying the elected cross-writer comparison. When the zero at `true`’s gap start is occupied, this production qualifier refuses while the original binary still succeeds using a different placement. Comparing complete replacements on that shared contract and its declared source profiles can establish a genuine source-cost or runtime difference. [Common observations on distinct outputs](../../../../dynamic-path-window/insertion/placement/comparison/installed-cross-writer/README.md) · [Occupied-gap and normal-file controls](../../source-stage/certified-controls.json)

## Reproduction

From this directory, run

```sh
python3 count.py | cmp - counts.json
python3 inventory.py | cmp - inventory.json
```

To regenerate the normalized import graph from the preserved independent build receipts, run

```sh
python3 capture.py --parent "$PRODUCTION_BUILD" --research "$RESEARCH_BUILD" \
  --sdk "$LEAN_SDK" --repo "$PATCHELF_REPO" --revision c4ea4e6 \
  --out regenerated.json
cmp regenerated.json verified-imports.json
```

The extractor requires matching bound source-selection, build and parent-audit hashes. It resolves each compiler-reported object against the actual producing module, rehashes the dependency artifacts and compares production and research source bytes against Git. The original production schema uses the verified one-import substitution in `Ordered`. Both `NativeWord` and `NativeWord64` have their own compiler records. A missing source reachable from a public root fails the count. This directly addresses the mistaken filename substitution in the [earlier comparison](../README.md). [Receipt extraction](capture.py) · [Source-cone calculation](count.py)
