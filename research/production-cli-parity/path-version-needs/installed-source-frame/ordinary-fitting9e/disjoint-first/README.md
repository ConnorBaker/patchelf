# Disjoint source read windows and equal-byte overlaps

The registered-path qualifier checks original virtual version and object reads against the bytes it proposes to change. Its earlier implementation produced the finite list of differing byte positions once, then scanned that list for every physical read, including reads in sections far from the string pool. With one occupied path this could scan hundreds of changed offsets for each original 24-byte symbol or two-byte VERSYM cell.

The comparison checks file fit and disjointness from every planned write window first. A window overlapping a planned assignment still takes the existing byte-value path. At the complete function type, `disjoint_first_exact` proves equality for every original file, write schedule, later read window and error. Rejected inconsistent writes and read windows outside the file retain their diagnostics. A byte shared with the assignment succeeds when its value is unchanged and fails when its value changes. [Implementation](Dirty.lean) · [All-input proof](DisjointProof.lean) · [Five controls](overlaps.log)

| Installed input | 9e original qualifier | Disjoint-first qualifier | Wall time saved |
|---|---:|---:|---:|
| Nix CLI, 703-byte request | 196.50 s | 122.70 s | 73.80 s (37.6%) |
| libnixstore, 537-byte request | 202.27 s | 171.20 s | 31.07 s (15.4%) |

These are wall times for `NormalFit.lean`, including qualification, evaluating the writer and chooser again and independently reopening emitted imports and version metadata. The two input jobs ran concurrently on the shared host in each trial, with other work active. Each job's launch time comes from the kernel process start tick; completion was sampled every 0.25 s. The comparison contains one full run per input and variant and carries no benchmark confidence interval. Both output files matched their independently produced ordinary outputs; the complete printed observations were byte-identical to the original qualifier's. [Original timing](../baseline-clock.jsonl) · [Candidate timing](fast-clock.jsonl) · [CLI](cli-published.log) · [Library](lib-published.log)

The comparison changes one 45-line research module to 64 lines, charging 19 physical lines in the public research import closure (6,159 → 6,178). The separate all-input equivalence proof is 35 lines. Of the 79 public research modules, ten depend on the revised helper. The other 69 keep the original source and compiler bindings. The affected ten compile against the same product and the same ordinary caller. [Rebuilt nodes](affected.json) · [Compiler output](affected-build.log) · [Proof dependencies](equivalence.log)

To reproduce, first materialize the original 9e sources with the adjacent replay script. Replace its one extracted `Dirty.lean` with this version, then rebuild the research imports in dependency order against the same production files. The optional `--disjoint-first` switch does this directly. Both variants use the same `--case` arguments. This changes research qualification cost. It leaves the patchelf executable on the pinned 9e build.
