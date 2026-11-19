# Native weakest-precondition proof of production DYNAMIC removal

Lean 4.29.1 can verify the executable compaction loop using its existing `Except` instance of `WPMonad` and its dependent-range loop rule. Applying the patch at this directory to the parent’s `Compact.lean` replaces two private induction/adapter proofs with one use of `Spec.forIn'_range`. The public compaction equation and downstream emitted-byte interpretation are identical, including their proof bodies. Both cover retained leading entries followed by one removed path entry and a terminator. [Original theorem and scope](../README.md) · [Source delta](range-wp.patch)

The loop invariant relates a cursor's prefix length to the concrete accumulator. Before the terminal iteration, the accumulator is the designated state at that index. At the final cursor it equals the requested output. The exception postcondition is false. The standard rule handles `yield` and `done`; the proof still establishes the current source index from the range decomposition, checks the retained and removed rows, and connects the final accumulator to the actual successful result. The unchanged decoder and byte-frame proofs still account for the interpretation of the emitted table. [Pinned range rule](https://github.com/leanprover/lean4/blob/f72c35b3f637c8c6571d353742168ab66cc22c00/src/Std/Do/Triple/SpecLemmas.lean#L823-L841) · [Pinned exception instance](https://github.com/leanprover/lean4/blob/f72c35b3f637c8c6571d353742168ab66cc22c00/src/Std/Do/WP/Monad.lean#L95)

The complete proof file grows from 171 to 174 physical lines and from 159 to 164 nonblank lines. The baseline counts include its audits, one of which disappears with its private induction lemma. On this obligation the explicit library rule gives an alternative proof principle at comparable source cost. A separate experiment running `Except.of_wp_eq` followed by `mvcgen [compactDynamicRows]` on the actual equality reached the loop and requested the same invariant. The tactic emits an experimental warning under default 4.29.1 settings. The passing proof uses the rule directly with warnings treated as errors. [Source hashes, costs and audit](comparison.json)

To replay from this directory, set `SDK` to the pinned SDK root and `PROJECT` to the already-built production Lean project used by the parent replay. GNU `patch` writes a separate temporary source.

```sh
set -eu
out=$(mktemp -d)
export LEAN_PATH="$PROJECT/.lake/build/lib/lean:$PROJECT/.lake/packages/Cli/.lake/build/lib/lean"
patch -s --fuzz=0 -o "$out/CompactWP.lean" ../Compact.lean range-wp.patch
(cd "$out" && "$SDK/bin/lean" -DwarningAsError=true -DmaxHeartbeats=200000 -j1 -o CompactWP.olean CompactWP.lean)
```
