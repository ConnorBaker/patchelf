# Three RUNPATH placements followed by standalone removal

`ThreePolicyRemoval.run src text` sets RUNPATH and then removes it from the emitted ELF. The second call receives only the current bytes. Under the source conditions below, `run_useful` proves actual success of this ordinary command and equality of the final and original executable observations. The original observation has no path. The setter's intermediate result carries the requested singleton path and the retained observations. The ordinary binary requires no supplied placement, earlier watch, certificate, or prevalidation. [Public command and controlling theorem](sources/RunThenRemove.lean) · [Implementation of both source cases](sources/ThreePolicyRemoval.lean)

**Stored string and fresh text.** Every source already admitted by the existing strong stored/fresh operation is admitted for the composition. In fact, every successful call of the strong setter returns a buffer with a valid standalone removal plan. Neither branch has acquired another source condition. The proof reconstructs the newly elected symbol context from the append readback, source layout and cell reads. A source 16-byte slot writable under the setter's protection also clears the trailing 8-byte deletion tag. The stored case derives a positive pool extent from the chosen readable string and a positive PHT count from the unique DYNAMIC owner. The fresh case reuses the original row-capacity and pool/slot separation proofs. Both independently reselect the emitted DYNAMIC and pool. [Shared inverse resource](sources/AppendedRemovalContext.lean) · [Stored](sources/StoredRemovalPlan.lean) · [Fresh](sources/FreshRemovalPlan.lean) · [Actual strong-set output](sources/PoolRemovalComposition.lean)

**Rehomed DYNAMIC and pool.** On the older useful rehome family, the prospective shift during deletion must clear the source-computed header, PHT, moved string pool, SHT and selected symbol reads. The earlier composition required a physically tight source solely to exclude the primary branches. That requirement is dropped here. If the ordinary setter chooses a pool branch, its own inverse law applies. If it chooses the discovered rehome placement, the independent geometry and symbol-support conditions establish the inverse on those emitted bytes. Whichever path returns, the same reader from ELF header to ordered tagged strings and selected names observes the result. [Dispatch and relaxed rehome resource](sources/ThreePolicyRemoval.lean) · [Earlier source geometry](../rehome-removal-composition/README.md)

The independent sufficient domain is the union of the original `SymbolRunpathChoice.Useful` and the supported rehome profile with ordinary source discovery. The optional `discover` computes evidence of this domain without constructing a target. It reuses the original source readers and program selectors. The public command calls the ordinary setter and remover directly. Its usefulness theorem does not require the optional checker to succeed. Completeness of all old rehome elections for every abstract supplied witness remains open. [Source-only evidence](sources/ThreePolicyAdmission.lean) · [Original automatic/supplied distinction](../no-spare-runpath/README.md)

| Original / request | Set policy | Intermediate | Removed | Selected names |
|---|---|---|---|---:|
| apt `83ecc278`, `libc.so.6` | Stored | `1b8bd6dd` | `8131e32f` | 55 |
| apt `83ecc278`, `$ORIGIN/lib` | Fresh | `a08d891d` | `c8907c4c` | 55 |
| `a471922c`, `xxxxxxxx` | Rehome | `e59f6384` | `da76c111` | 9 |
| `a471922c`, `shared` | Rehome | `92e89542` | `e4feaf59` | 9 |
| One extra slot and adjusted watch `5d7becc8`, `shared` | Rehome | `e653b683` | `59f39e97` | 9 |

Each row passed the source-only checker. The ordinary executable produced exactly the same intermediate and final files as a second process that explicitly saved and reopened the intermediate buffer before standalone removal. All intermediate/terminal outputs were read afresh. Increasing capacity without shifting the old adjacent watched section fails the original rehome election. On modified apt, symbol 3 designates the vacant first byte as a named empty string; the fresh writer's resource rejects the overlap and the fallback fails its missing static table. Both diagnostic refusals preserved the destination sentinel. [Replay and hashes](controls.json) · [Earlier extra-slot falsifier](../rehome-removal-composition-review/README.md)

The common meaning preserves all nine registered dynamic string tags in the chosen path/nonpath projections and the ordered names of the DT_SYMTAB-associated, section-counted symbols. The result does not claim full dynamic symbol identity, all relocation operands, provider lookup, raw-store cleanup, old watched effects after removal, or reconstruction of the original file. Section-declared counts can omit an ordinal actually used by a PLT relocation. Some AArch64 relative relocations also carry no symbol lookup. Those require an operation-sensitive observation of their own. [Selected-reader scope and short-count counterexample](../runtime-symbol-runpath-choice-independent/README.md)

## Build, direct execution and checks

Use the frozen [prior source-qualified composition](../rehome-removal-composition/README.md) assembled from the same pinned RC2 SDK and Mathlib. Copy that build's verified `imports` to a fresh `$BUILD/imports`, compile the nine ordered additions, and run the ordinary CLI without a prevalidation flag. The separate replay covers both direct and explicitly reopened intermediate files. [Source and owned-axiom pins](verification.json) · [Replay](replay.py)

```sh
for m in AppendedRemovalContext FreshRemovalPlan StoredRemovalPlan PoolRemovalComposition ThreePolicyRemoval ThreePolicyAdmission ThreePolicyCompositionMain RunThenRemove RunThenRemoveMain; do
  python3 ../trailing-path-removal/compile-leaf.py "$BUILD" "$m" "$PACKAGE/sources/$m.lean" "$LAKE" "$MATHLIB" || exit 1
done
(cd "$MATHLIB" && LEAN_PATH="$BUILD/imports" "$LAKE" env lean --run \
  "$PACKAGE/sources/RunThenRemoveMain.lean" "$INPUT" '$ORIGIN/lib' "$MIDDLE" "$REMOVED")
python3 replay.py --source "$BUNDLE/original-no-spare.elf" --imports "$BUILD/imports" \
  --lake "$LAKE" --mathlib "$MATHLIB" --out "$NEW_CHECK"
```

The nine additions cost 404 physical/382 nonblank project Lean lines, including proofs, qualifier and two CLIs. The ordinary CLI cone is 334 modules/29,549 physical/27,135 nonblank, against 315/28,443/26,108 for the earlier three-placement setter. The diagnostic CLI imports 334/29,598/27,183. Counts traverse compiler-reported project dependencies and include erased proofs. No production code is retired. Some proof bodies reconstruct context and readback that prior theorems hide. Keeping those witnesses in the shared construction would be a concrete design change to evaluate against both callers. [Measured costs](source-costs.json)
