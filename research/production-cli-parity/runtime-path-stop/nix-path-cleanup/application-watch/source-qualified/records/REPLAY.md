# Compiler and kernel verification

Run from the source-qualified packet in the research checkout. Use Lean 4.29.1 and the built production Lean directory at commit `ba409658e258ab1f15f7b4905f749b9c9407d891`. Supply a new work directory. The parent packet's Git source objects and the fixed-source-meaning archive must be available in the checkout.

```sh
python3 verify.py --lean "$SDK/bin/lean" --project "$PRODUCT/lean" --work "$NEW_WORK"
```

The verifier reconstructs every research module from the manifest. It discovers the import graph with `lean --deps` and compares the ordered imports with the compiler's report against the real artifacts. Discovery placeholders live outside the compilation and kernel search paths. All selected research modules compile with warnings as errors and the default limit of 200,000 heartbeats. Each research receipt binds its source, compiler, direct imports' recursive input and output digests, and emitted artifact facets. The verifier checks the available production and SDK artifacts against the recorded digests. Each public root is checked with `leanchecker`. The named public laws are also audited for their axioms.

The catalogue counts each project source once per root, including production dependencies. It records external modules separately by ownership. The physical and nonblank counts cover Lean source only. Standard library inputs appear as SDK dependencies. `JointMain` is the callable command. `JointUseful` proves source-resource admission. `JointProbe` executes source qualification. `WatchMain` is the prior command. `BranchRead` diagnoses the preferred branch and `CleanPlan` compares the cleanup systems. The groups in the catalogue expose the cost of combining these callers without double-counting modules.

The initial preparation started on provisional root snapshots. The final registered sources and all retained compiler inputs were checked again during the serial build. The frozen graph and root checks govern the counts.

The eighth proof root, `JointCompatibility`, compares the earlier and current commands on every input meeting its stated hypotheses. Its compiler-reported SDK imports include `Lean.Elab.Tactic.Basic` and `Lean.Util.FoldConsts`. The project source counts exclude the SDK. The catalogue pins those imported SDK artifacts. Every module and root in the seven-root catalogue was compared with the expanded catalogue. The final command and source-admission paths have identical counts and artifacts in both.
