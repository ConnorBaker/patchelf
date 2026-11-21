# Temporary singleton ADD is not unconditional REMOVE+REPLACE

The actual `OrderedAdd.DependencyEdit.request/apply/tagged` at product `912e9c71` is used throughout. No allocator, solver, Flags, native, or guest was rebuilt or changed.

For original name list xs and NUL-free counted `name`, singleton ADD(name), then the simultaneous action DROP(name)+REPLACE(old,name), equals standalone REPLACE(old,name) **iff name is absent from xs**. `Compose.exact_iff` (namespace `TemporaryDependency`) proves both directions without old≠name, distinctness, nonempty-name or distinct-reader assumptions. `counted_exact_iff` uses actual ADD. `NoNull.counted_of_noNull` reuses the existing private Basic scanner theorem through Lean `import all`, supplying its counted equality from actual `StringTable.NoNullBytes`.

`Tagged.tagged_exact_iff` and `tagged_counted_iff` prove the same exact equivalence for actual tagged observations: no original `(1,name)` may occur. Non-NEEDED tags and interleaving are preserved, including non-NEEDED rows whose text equals name. This condition applies separately to each independently elected original reader: absence from only the linked list is insufficient.

Raw-byte qualification matters. ADD observes `(StringTable.findNullFrom name 0 0).getD name`; DROP and REPLACE compare raw request bytes. `empty_iff` shows a mismatched temporary spelling already fails on an empty original. The executable control `f\0x` adds `f`, which DROP(`f\0x`) fails to erase. There is no unconditional all-original-list composition: `[name]` refutes it even when old=name; duplicate occurrences are all removed by DROP. These are observer/action theorems, not physical source-to-output success or retention of versions/cache.

## Stronger alternative

Dropping only the source-certified temporary head, then standalone REPLACE, preserves arbitrary pre-existing new names (`drop_head`, `tagged_drop_head`). The semantic target is one tail operation; no new observer/parser is required. However the current `neededSlots` computes both `goal=e.apply oldNames` and shrink `keep` from a **value-only** e.change. Such an action cannot distinguish the prepended occurrence from original equal spellings. An actual implementation must carry the source-elected first NEEDED row into the keep decision and derive each reader's original target, with compaction/alias rights. No exact production line saving or useful acceptance is claimed; implementing only a tail-list equation would leave this physical seam open.

## Verification and cost

Four research leaves add 202 physical lines including 31 executable-control lines. Actual transitive kernel consumer: **56 modules / 7,519 physical / 6,735 nonblank / 81 direct imports**. Product delta zero, retirement zero. These modest costs are proof-comparison costs, not a production concision result. `bindings.json.gz` records original donor sources/facets and actual leaf compiler imports; non-module upper leaves emit only primary .olean, while NoNull module emits private/server/IR too. No emitted upper IR is claimed for the other three.

`cases.log` has four independent reader outcomes `[true,false,true,true]` and nine passing executable controls (duplicates, old=name, empty spelling, embedded NUL and tagged interleaving). Generic equivalences use only standard axioms, and `leanchecker Cases` passed. Finite controls are compiled evaluation, not a loader theorem.

Replay: `python3 replay.py --lower /authenticated/912-prefix --sdk /Lean4.29.1/bin`. It verifies all 52 imported product module records, rebuilds only the four own leaves in a self-cleaning directory, checks exact artifacts and imports, then checks the kernel. No full product build.

## Cleanup

Both donor loans released and source handed off by immutable Git. The own 17-file proof tier was removed after scoped registered-root/intermediate-link and process checks, repeated immediately afterward, with no incoming references or live processes. `cleanup.json` records scope and exclusions; **548,864 last-link allocated bytes** reclaimed. No donor/native/input copies removed.
