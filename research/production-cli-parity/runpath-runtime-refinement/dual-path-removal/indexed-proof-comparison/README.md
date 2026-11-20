# Removal proof architecture: retain the writer, expose source provenance

Do not adopt a second indexed compactor or start another full readback stack. A small compiled indexed formulation exposes source origins more directly, but it does **not** yet shorten the complete obligation. The promising next step is a bounded source-only checker that constructs the existing copy certificate from original bytes and the actual planned assignments.

The reviewed source is `93ff7fbbf35c976893eedb38cf4e9db3ae1c84b4`. Its [five-helper frontier](../source-proof-frontier/README.md) is conditional readback, not whole useful removal. `RemovalRowCopies` still supplies raw source grounding and membership in the actual assignment list. Mapped runtime observation, relocation-check success and normal publication also remain open at this cut. None of those obligations disappears because the copy proof is expressed with a library filter.

## Small executable comparison

[Indexed.lean](Indexed.lean) selects `table.rows.zipIdx.filter (retained ∘ Prod.fst)`, then uses a second `zipIdx` and `mapM` to create the same intended copies. It retains the original NULL record, cleared tail, reversed assignment precedence and MIPS slot adjustment. Two universal theorems prove that selected rows have actual original indices and that their ordered projection is the stable filter.

The proofs use existing Std APIs, not Mathlib or a new geometry library:

- `Array.mem_zipIdx'`, SDK 4.29.1 `Init/Data/Array/Range.lean:306`, recovers the original row and bounded index.
- `Array.filter_map`, `Init/Data/Array/Lemmas.lean:1483`, and `Array.zipIdx_map_fst`, `Init/Data/Array/Range.lean:240`, establish the stable row projection.

| Local component | Physical lines |
| --- | ---: |
| Actual imperative assignment definition | 17 |
| Indexed definition plus selection | 13 |
| Required source-index and stable-order laws | 9 |
| Indexed subtotal before equivalence or integration | 22 |

The subtotal is already **five lines larger**. An all-input equivalence to the existing loop, automatic copy membership and actual caller migration have not been proved. Therefore the 12-line indexed assignment body is not a measured replacement or a concision result. The prototype remains unselected. The standard-axiom audit of its two selection laws reports only `propext` and `Quot.sound`.

## What the real reader and alias controls require

[Controls.lean](Controls.lean) runs the actual `DynamicRows.assignments`, `StoredNeeded.emit`, `Licensed`, `Format.put` and `Format.rows`. Across ELF32/64 and both endiannesses, 24 cases first decode the source, compare **entire assignment lists** against the prototype, then check emitted row order, duplicate occurrences, original NULL copying, zero tail and compatible coincident writes. Additional controls distinguish:

- Two overlapping tables can request conflicting compacted bytes even when each decodes independently. The shared license refuses them.
- A moved `MIPS_RLD_MAP_REL` row changes its numeric value to preserve its slot-relative referent. Plain filtering of raw `(tag,value)` pairs is false there. The current raw-row theorem is conditional on its explicit copy certificate; the intended i386 sufficient family must disclose the restriction rather than generalize to all machines.
- The original NULL has value 37. On a trailing-path input, copying that value preserves an equal protected source alias. Replacing it by a canonical zero NULL fails the license. Semantic termination alone does not discharge the declared byte frame.

These are byte-array subfunction controls, not newly admitted whole ELF files or loader adequacy. Finite exact comparisons do not prove all-input equivalence of the prototype. [Actual results](controls.log) and [audit](audit.log).

## Complete costs at the current boundary

| Actual source root | Project modules | Physical | Nonblank |
| --- | ---: | ---: | ---: |
| `removePaths`, through `ClassNeeded` | 10 | 3,180 | 2,813 |
| Conditional `ClassRemovalStrings` consumer | 15 | 3,665 | 3,261 |
| Its five added proof helpers | 5 | 485 | 448 |
| Normal `Patchelf.Main` source graph | 79 | 23,821 | 21,309 |

[Exact source hashes and consumer inventory](cost.json) come from the actual imported project-module set. The [normal command inventory](main-source-cost.json) follows exact source import headers, including `public meta import`; external SDK and Cli are excluded. It is a source count, not a new linked-command build or proof-rebinding claim. The five proof helpers are not consumed by Main at this cut. Retaining this prototype alongside them adds its source and retires nothing. No matched complete-operation saving has been established.

## Recommended bounded continuation

Keep the actual writer. A sufficient source checker may enumerate the stable kept indices and validate original raw fields, original NULL and membership in the already computed planned copy assignments, then construct `RowCopies`. Such a checker must read only original bytes and planned assignments; future emitted-row success, validation or writer WP cannot define its acceptance. It should accept the four real positive sources, preserve equal-value aliases, refuse conflicting writes, and charge its checks and repeated scans. It establishes a useful supported family, not complete producer provenance or universal MIPS support.

The removal owner accepted this direction for investigation; no checker result or whole useful success is claimed here. The existing shared frame and scanner proofs remain consumed. A new narrow frame or codec abstraction must retire actual caller dependencies before being presented as a simplification.

Reproduce this discriminator against the exact source/artifact parent:

```sh
python3 replay.py --lean /path/to/lean-4.29.1/bin/lean \
  --source /path/to/93ff7fbb/lean \
  --imports /path/to/coherent/parent/imports \
  --out /path/to/new-empty-result-directory
```

This hashes all 15 parent source inputs, freshly compiles one candidate leaf, audits its laws and runs the controls. It checks parent artifacts remain unchanged. It does not rebuild a second closure or claim an independent ancestry audit of that parent. [Receipt](receipt.json) preserves failed harness attempts and generated count corrections.
