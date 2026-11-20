# Section-name storage over a GNU dependency word

On the i386 fixture, replacing `libchoice.so` with `other.so` normally changes the mapped GNU version provider at file offset 21924. Move the complete section-name string table to file offset 21504, retaining its original strings and all section-name indices. Vary only its declared size at the selected boundary. The actual source reader admits every input. [Fixture generator and replay](replay.py)

| Declared section-name extent | Provider word writable | Earlier replacement | Simultaneous sparse plan | Normal spelling caller |
| --- | --- | --- | --- | --- |
| Original, relocated clear, or ending exactly at 21924 | Yes | Succeeds | Succeeds | Succeeds |
| Includes one or four bytes of the provider | No | No stable stored mapping for version metadata | Path index overlaps retained data | Succeeds through fallback |

Every successful output passes the actual cache-absence reader. The ordinary stored step succeeds on all five sources, but finishing that step fails on all five. On the clear controls the earlier success comes from finishing the fitted candidate. The test checks the real producing branches. It supplies no evidence that all possible earlier replacements preserve cache absence. [Lean calls](Probe.lean) · [Exact diagnostic output](results.txt)

At production tree `136f2c8e`, `MappedVersym.pointerAllowed` uses `View.exclusive` on changed provider and alternative pointer words. The elected section-name table has kind STRTAB. Even one overlapping byte disallows that write. In the separate fitted allocation path, `ClassView.makeRoom` checks disjointness of all file-backed sections and the three header tables. These mechanisms account for the failed alias strategies on their respective paths. The controls do not discharge the higher-order fallback or all NOTE interpretations.

Run `python3 replay.py --repo /path/to/built/product --lean /path/to/lean-4.29.1/bin/lean`.
