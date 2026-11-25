# What the finite search guarantees

There is one finite list of eligible byte assignments for each original field. A solution is a single compatible set of byte demands containing the seed and at least one complete offer per field. This condition can be stated using the original positions and requested bytes without running the search. It allows shared positions, repeated fields and any number of identical demands. [Definition and completeness proof](Choice.lean) · [Original offers and selector](JointSpelling.lean)

For a compatible initial seed, `select_iff` proves that the recursive search returns an assignment exactly when a solution exists. Lean's `List.findSome?` retries later offers after a recursive miss. Pruning a conflicting prefix preserves completeness because any subset of a compatible cell assignment is compatible. The proof of this last property uses the standard `HashMap.ofList` fold/lookup laws and handles duplicate keys with agreeing values. `grouped_complete` also covers the actual fast path that moves singleton offers ahead of branching fields. Its output is compatible, includes the seed and contains a whole offer from every original field. [Recursive and singleton laws](Choice.lean)

For example, let the first field offer byte 11 or 12 at offset 0. Let the next field offer 12 at offset 0 with either 5 or 6 at offset 1. With a retirement seed of 99 at offset 2, the actual search backs out of 11 and selects 12 and 5. Replacing the second field by alternatives 20 and 21 at offset 0 makes the search fail even though each of the four individual offers is compatible with the seed. These are executable Lean controls.

```lean
import Choice
open FixedSpelling JointSpelling
private def src : ByteArray := ⟨#[0,0,0]⟩
private def seed : Cells := [(2,99)]
private def early : List Cells := [[(0,11)],[(0,12)]]
private def late : List Cells := [[(0,12),(1,5)],[(0,12),(1,6)]]
private def conflict : List Cells := [[(0,20)],[(0,21)]]
#guard select src [early,late] seed == some [(0,12),(1,5),(0,12),(2,99)]
#guard select src [early,conflict] seed == none
#guard (early ++ conflict).all fun x => decide (Compatible src (x++seed))
```

Product research revision `4ec9d783c` validates the computed retirement, then uses an empty search seed by default. Its optional mandatory-retirement policy passes the retired cells as the seed. `retire_then_install` proves the final byte rule for both policies. Every assigned field byte wins. A retired byte survives at an address absent from the field assignment. An address absent from both retains its source byte. The search law starts after offers have been qualified. It does not establish that the generator admitted every feasible ELF layout or that the subsequent ELF readers reelect their fields. [Actual retirement and offer lookup](JointSpelling.lean) · [Existing string lookup theorem](../fixed/read-spelling.md)

The optional proof module adds 106 lines and no editor code. It imports the existing 93-line joint experiment, 72-line fixed assignment and seven project-owned editor modules totaling 2,842 lines, for a 3,113-line project source cone at `4ec9d783c`. Of the 106 lines, 47 establish the resource and the recursive search laws, 45 cover singleton partitioning and the combined result, and 14 complete the retirement law and module. The singleton cost includes the invariant for Lean's accumulator-based `List.partitionMap`. The research proof imports no additional package. [Full fixed source cone](../fixed/README.md) · [Proof source](Choice.lean)

A second fresh kernel check used the same 106-line proof and the generalized request realizer at `64889c82a` (JointSpelling blob `25c2a3144e60221d48e9b0ca3e7b58d81cd3b941`). Its joint module has 97 lines, bringing that source cone to 3,117. Both totals use the frozen Git sources. The earlier count of 3,117 for `4ec9d783c` mixed the two revisions. The same replay below checks the generalized source by substituting `64889c82a` for `4ec9d783c`.

To check against the measured selector from the research checkout root, with the existing selected editor and Batteries build available:

```bash
set -eu
r=$PWD
w=$(mktemp -d)
trap 'rm -rf -- "$w"' EXIT
export PATH="$HOME/.cache/patchelf-research/sdk-recovery-20261120/lean-4.36.0-rc2-linux_aarch64/bin:$PATH"
export LEAN_PATH="$w:$r/editor/.lake/build/lib/lean:$r/editor/proofs/.lake/packages/batteries/.lake/build/lib/lean"
git show 4ec9d783c:research/denotation/package-binding/joint/JointSpelling.lean > "$w/JointSpelling.lean"
git show 2a95f73ba:research/denotation/package-binding/fixed/FixedSpelling.lean > "$w/FixedSpelling.lean"
cp research/denotation/package-binding/joint/Choice.lean "$w"
cd "$w"
for m in FixedSpelling JointSpelling Choice; do lean -DwarningAsError=true -o "$m.olean" "$m.lean"; done
leanchecker --fresh Choice
```
