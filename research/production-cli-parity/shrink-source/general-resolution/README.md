# Ordered raw-path resolution

This additive proof covers the actual `Patchelf.Elf.ShrinkPath.select` and
`selectRole` at production source `1d31070f84623d2544d095528e032eb9ef5d6563`.
It changes no production definition, import or caller. `Flags.lean`'s role-aware
shrink branch calls `roleRequests`, which calls this same `selectRole` for each
source consumer. This is a selector theorem, not a theorem of the whole flag or
of filesystem IO.

`select_useful` quantifies over arbitrary ordered directories and dependency
occurrences. Its independently supplied environment is a pure byte-filename to
Boolean function. The actual `Except` probe must return that answer only for
`reached`, a finite list computed by dependency resolution. The conclusion is
successful execution of the actual selector and equality to `resolution`.
`admissible` is an executable finite sufficient check, and
`admissible_useful` proves its implication. Controls include a literal checked
certificate applying that theorem, separate from the runtime assertions.

The semantic consequences are not merely loop-state agreement:

* `remaining` characterizes unresolved occurrences as the source dependencies
  with no eligible provider in the directory prefix. Filtering retains their
  order and multiplicity.
* `contributes` characterizes the probed pending-list decrease as
  supplying an occurrence not supplied by any earlier eligible directory.
  The current directory is probed only when it is itself eligible.
  Together with `next`, this gives first-provider directory retention; relative
  components are retained independently, as in the production policy.
* `select_congr_reached` allows arbitrary changes outside the reached list,
  including errors. It does not discard failures on still-needed names.
* `selectRole_useful` uses the actual last RUNPATH, otherwise last RPATH,
  and the role's own ordered NEEDED occurrences. It makes no equality
  assumption between different consumers' requested paths.

Raw details are retained deliberately: `/opt` is a byte prefix of `/options`,
duplicate names cause duplicate algorithmic queries, nonempty relative
components bypass probes and prefix restrictions, empty components probe
`/NAME`, and rendering retains the production empty-output convention. A
leading empty component can resolve a dependency without appearing in the
result; an interior kept empty component can append a colon. This is the
production search policy, not a new loader or POSIX path specification.

The finite environment is a supported abstraction. Actual `roleRequests` uses
`StateT ... IO` to cache each filename's first successful `libraryMachine`
answer across roles. Repeated selector occurrences therefore need not cause
repeated physical opens. Its machine matching, missing-file handling, other IO
errors, filesystem changes and publication require a separate per-execution IO
refinement. No global read-only-world assumption or raw IO success is asserted.

## Reproduction and cost

Use a source-consistent built parent, including its pinned Cli package:

```sh
python3 verify.py --lean SDK/bin/lean --project BUILT_PARENT/lean --out FRESH_DIR
```

The runner compiles the two additive modules with Lean4.29.1, warning-as-error
and default200k heartbeats, audits every declaration owned by `SemanticSearch`,
executes thirteen controls, and records compiler-derived transitive project
imports and their actual artifact facets before/after execution. It inherits
the established production parent; it does not reconstruct its build history.
SDK modules are excluded from source counts, project meta imports are followed.
The checked replay report and lossless records are included in `evidence/`.

`SemanticSearch.lean` is188 physical/173 nonblank lines; its complete non-SDK
proof cone is3 modules,322/286. The generic `filterM` transport is proved once
through the pinned tail-recursive `filterAuxM`; standard `List.forIn_cons`,
`filter_filter`, `length_filter_lt_length_iff_exists`, and membership lemmas
handle the rest. No new library or helper import is added. This adds general
coverage: it is not a measured production reduction or retirement.

The historical `RawSearch.lean` covers two directories and one dependency,
using IO-specific association lemmas. Its complete file currently fails on this
parent because the legacy cache callback gained a NoteFrame parameter; the
exact failure is retained. It has not been silently treated as a live baseline
or retired. The new role theorem uses the current actual interface. Historical
failed proof attempts remain compressed separately; the final portable replay
is authoritative for this additive source. A separate strict joint import with
the actual `Patchelf.CLI.Flags` passes; this checks interface compatibility,
not an IO/CLI correctness theorem.
