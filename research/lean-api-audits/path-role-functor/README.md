# Strict and partial DYNAMIC string requests

On production `42bfde9a0ee214e415107ce7b4c00a8011b51130`, one ordered
NEEDED substitution lifts over both `Id ByteArray` and `Option ByteArray`.
The enclosing SET action also needs to introduce the requested path payload.
Lean core supplies both operations through `Applicative`. Each occurrence uses
the original name as its single lookup key, and the last matching option wins.
An unresolved partial reference remains unresolved. A SET introduces the text
through its first NUL while making the absent-path decision on the entire counted
operand. The original mode and path multiplicity rules follow directly from
`PathRoleValue.setPath`.

[Compare.lean](Compare.lean) proves the row and SET equations on every input.
[Callers.lean](Callers.lean) substitutes these definitions into the three
original callers and proves equality of the complete results, including
the callback returned by bare replacement and all fallback errors.
[Order.lean](Order.lean) gives a kernel-decided counterexample to using the
same partitioned observation for bare replacement. Moving one path across
one dependency preserves both ordered subsequences and changes the ordered rows.

[The staged substitution](alternative.patch) preserves the original strict
entry point. ClassPlacement and its unchanged PathRoleRequest proof compiled
together on 4.29.1, with warningAsError and 200000 heartbeats. Leaving the
strict result type inferred propagates Id into List.map and two existing simp
proofs fail. The explicit result type restores both. The four measured files
grow from 1763 to 1771 physical and from 1569 to 1574 nonblank lines.
The three comparison files add 90 research lines if retained. The full staged
replacement and native suites were not built. The complete-caller equivalences
use the frozen, unmodified production imports. Recommendation: keep current
production for this comparison. Any trial motivated by runtime savings needs
to measure the actual mutation; the projected partial SET avoids walking all
rows for a rename when its replacement list is empty.

To reproduce the comparator, build the pinned repository's lean project with
its pinned toolchain, point LEAN_PATH at the compiled library and Cli dependency
and prepend a fresh local directory. In that directory copy the three proof
files, then run each sequentially with
`lean -j1 -DwarningAsError=true -DmaxHeartbeats=200000 -o NAME.olean NAME.lean`
in order Compare, Callers, Order. To inspect or build the staged code in a
separate checkout of the pinned commit use `git apply alternative.patch`.
