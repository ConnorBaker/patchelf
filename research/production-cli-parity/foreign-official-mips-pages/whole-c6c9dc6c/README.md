# Regression status for the MIPS aligned-insertion and residual-row comparison

All 155 historical script verdicts on `c6c9dc6c4f3c452ec108cc8629dccb12fbd0ecbd` match the archived `7e6a0ef5`, `bbfc831e`, and `a0b6d2d3` runs. Its normal native executable has SHA256 `7ef52a1713172ca365539b3843a16e7b5135441369f52bb14791913b28ee8d3c`. The product changes MIPS path growth to consider aligned backing insertion, retains observable dormant DYNAMIC rows and their known string values, and shares the mapped-role interpretation. The unchanged suites check existing behavior on AArch64 Linux. The two host-fixture MIPS tests still skip, so their verdicts supply no affirmative evidence about the new MIPS cases. [Predecessor three-way comparison](../whole-growth-7e6a0ef5/README.md) · [Per-script evidence](results.json.gz)

| Corpus | Passed | Failed | Skipped |
|---|---:|---:|---:|
| Upstream `2b4b49d36b62690860414dd127f567be4f1f3208`, including the literal invalid-ELF script | 65 | 0 | 9 |
| Historical local `d9e544f6e1f3d6e0edfe962345efbe9e81490602` | 79 | 1 | 1 |
| Revised case 60 and source-tracked case 61, reported separately | 2 | 0 | 0 |

The upstream skips come from five x86-64 layout requirements, two host fixtures without MIPS_RLD_MAP_REL, one ELF32 requirement and one linker-dependent VERDEF placement. Seed 20261119 produced 25 successful property trials and six skips. The historical local failure remains case 60's strategy diagnostic, and the local linker-dependent version-section test skips. The separate case 60 is from `608d6f6dfcf3549ed7ead9c847b8867c65ab319f`. The strengthened case 61 is from the actual product source. The original scripts and tools match the archived comparator by digest. [Sources, property trial results and supplemental transcripts](results.json.gz)

All 63 top-level fixture names match the archived comparison. This run regenerated those fixtures in a new directory. Nine hashes match the old cohort, including five of its 58 ELF files, `contiguous-note-sections`, `contiguous-note-sections.o`, `libbig-dynstr.debug`, `libbig-dynstr.so` and `too-many-strtab2.o`. The table compares verdicts across those builds. The prior three-way run used byte-identical fixtures for all three peers. [Exact file digests, native inputs and comparator deltas](results.json.gz)
