# Production source costs through the corrected cache writer

The corrected joined production writer contains **28,487 physical Lean lines**, 3,499 more than the original port. The project files imported by its executable account for 22,876 lines, up 3,380. The changes after the earlier accepted `ce64dc3` snapshot add 56 physical lines to each scope. Each cell below gives file count, physical lines and nonblank lines. The executable cone overlaps the full production inventory. [Exact revisions, category totals and changed blobs](production-source-cost-closure.json) · [Historical measurement and exclusions](production-source-costs.md)

| Source snapshot | Production Lean | Main import cone | Tests and fixtures |
| --- | ---: | ---: | ---: |
| Original port `82271d0` | 58 / 24,988 / 22,636 | 47 / 19,496 / 17,546 | 58 / 4,116 / 3,395 |
| Earlier accepted suite cut `ce64dc3` | 82 / 28,431 / 25,779 | 70 / 22,820 / 20,584 | 84 / 6,555 / 5,720 |
| ByteArray instance `52c4f01` | 82 / 28,444 / 25,789 | 70 / 22,833 / 20,594 | 84 / 6,555 / 5,720 |
| Compact cache candidate `69cfff8` | 82 / 28,478 / 25,820 | 70 / 22,867 / 20,625 | 85 / 6,636 / 5,797 |
| Corrected joined producer `3b5f6f9` | 82 / 28,487 / 25,828 | 70 / 22,876 / 20,633 | 85 / 6,636 / 5,797 |
| Additional cache tests `90c34b6` | 82 / 28,487 / 25,828 | 70 / 22,876 / 20,633 | 85 / 6,672 / 5,833 |

The 13-line change at `52c4f01` reaches the executable through file-trailer equality. At `69cfff8`, the compact cache writer adds 34 production lines and its tests add 81. The comparison from `69cfff8` to `3b5f6f9` is between integration snapshots on divergent Git lines. The latter snapshot incorporates a 21-line transfer between program-observation modules, a five-line net increase in pool growth and four more lines in the cache writer. The net production increase across the two snapshots is nine. The other changed blobs there are documentation. The linked build receipt identifies the same pair as source-compilation inputs. [Changed files and line deltas](production-source-cost-closure.json) · [Corrected binary provenance](cache-placement/corrected-build.json)

After the producer was frozen, `90c34b6` changed two tracked test blobs, adding 27 net lines to the cache shell test and nine to its C fixture. Every production blob and Main source count is unchanged. The earlier cache-specific run exercised 45 controls. The updated harness has two additional growth controls covering compact placement and its fallback; its 47-control scope is separate from the 75-script repository suite. This ledger performed source counting only. [Earlier controls](cache-placement-69cfff8/README.md) · [Updated harness](../../lean/tests/cases/59-cli-resolution-cache.sh) · [Historical suite](final-ce64dc3.md)

### Selected and optional research costs

The selected section-free runtime removal CLI imports 37 project modules, 4,743 physical / 4,151 nonblank lines. The requested-meaning theorem imports 46 modules, 5,929 / 5,232. Neither imports `DirectBoundary`. The optional proof agreeing with the older checked domain imports 123 modules, 15,404 / 13,957, including the stronger reader. These cones overlap and are never summed. They prove a bounded trailing deletion under stated source resources. They have retired zero production code. The larger guarded direct-activation proof has a different contract and source cone. [Research costs and membership](../dynamic-path-window/insertion/placement/comparison/runtime-removal/cost.json) · [Independent direct and low comparisons](../dynamic-path-window/insertion/placement/comparison/runtime-direct-independent-review/README.md)

### Reproduce

Run the same classifier used by the historical audit. It reads exact Git blobs and computes transitive imports from comment-stripped `Patchelf.Main`. Proof-containing files count in full. Tests, local C/FFI, documentation and configuration have separate categories. External Lean, Std, Mathlib and Cli sources are excluded from project counts. Runtime, binary size and semantic coverage are different measures. Regenerating the original four-snapshot full ledger with the updated driver reproduced its exact stored bytes. [Driver](production-source-costs.py) · [Earlier full ledger](production-source-costs.json)

```sh
python3 production-source-costs.py --compact \
  --refs 82271d0 ce64dc3 52c4f01 69cfff8 3b5f6f9 90c34b6 \
  --out /tmp/patchelf-production-source-cost-closure.json
cmp /tmp/patchelf-production-source-cost-closure.json production-source-cost-closure.json
```
