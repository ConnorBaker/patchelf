# Rename designation and factorization

No new mathematical notion is needed. `Function.FactorsThrough goal observe`
means that equal observations give equal goals. An explicit interpreter composed
with `observe` supplies both executable code and that law. Existing `Except.map`,
`Option.map`, `Array.map`, and `List.map` implement the uniform-name example here.
The actual observer's errors and NoName/nonzero-empty distinction are retained.

On the two supplied valid source files, actual eff4 `pathNameRoles` results are
equal, including declared/runtime names and ordered dynamic string views.
Nevertheless actual `renameNamesGoal`, using the actual `renamedSymbols` result
for `stub -> swap`, differs. Both goals change the declared selected name to
`swap`. The shared file also changes runtime names to `swap`; the copied file's
runtime goals remain `stub`. Both goal computations succeed. The cause is the
actual comparison of symbol-field and first-NUL string physical origins in
`RenameNames.lean`, not a different spelling or failed target construction.

Thus this origin-designated goal cannot factor through those names-only views.
This does not prove the current explicitly origin-designated contract wrong.
To specify uniform renaming of enrolled names, the compiled `uniform_names`
law suffices. To keep the current designation, expose the association/designation
in the semantic input (ordinary products/indexed selections suffice), then give
an explicit interpreter. Merely changing the writer or its allocation policy
cannot make this particular goal a function of a view that forgets designation.
A source may affect realization feasibility without changing requested meaning;
this test compares the goals themselves, not emitted layout choices.

`Designation.lean` compiles three general laws against the actual eff4 readers.
The pair is an executable finite counterexample, not a kernel reduction of two
196608-byte files. `obstructed` is the universally proved implication from equal
observations/different goals to failure of factorization. `Audit.lean` reports
only standard axioms (two laws use none). No native run or new product build was
performed; the parent owns those separate controls.

Mathlib's existing definition and `factorsThrough_iff` were inspected at commit
`25af27fb7047bced697eba2c9c7932584be12c21`,
`Mathlib/Logic/Function/Basic.lean:846,895`. Its installed artifacts use Lean4.36;
this replay uses production4.29.1 and the exact core definition instead of
importing incompatible artifacts. The converse existence proof uses
`Function.extend`/`Classical.choose`; it does not synthesize an executable
interpreter or choose the right observation.

Replay with the already consistent eff4 product source/artifact tree and the
source pair (hashes are checked):

```sh
python3 replay.py --lean /SDK/bin/lean --parent /EFF4/repo/lean \
  --shared /INPUT/shared.so --copied /INPUT/copied.so --out /NEW/OUT
```

The replay verifies all indexed project source/artifact identities, compiles and
runs only the two additive leaves, and records direct compiler dependencies.
It reuses the established parent; this is not a new full parent ancestry audit.
`parent-source-index.json.gz` includes all 80 project imports, including meta and
proof dependencies. The diagnostic's parsed source cone is 81 modules, 25134
physical/22471 nonblank lines; these are source sizes, not runtime/binary sizes.
The whole added proof/diagnostic/support costs are generated in `report.json`.
No production source or semantic API was changed.
