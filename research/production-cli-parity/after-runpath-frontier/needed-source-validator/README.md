# Source qualification for the production typed validator

Production replacement can legitimately use a string code in both its runtime and linked version-need pools and still fail the ordinary parser. That parser selects its own string pool by section name. On the retained counterexample the first two pools admit code 174 and the named pool contains only 157 bytes. Both native runs using the appropriate versioned provider succeed, while the ordinary CLI rejects the result and preserves its destination. [Exact inputs, diagnostics and provider observations](named-pool-control.json).

For the real sparse word plan, `NeededValidation.Ready src ws h` requires source header and validator success, byte authority for the ELF headers and tables, authority for string, symbol and versym section bytes, and finite conditions on the **resulting codes** in each actual source DYNAMIC row. Those codes are calculated from the source fields and proposed writes. The same-size emitter preserves raw section lengths, so changed GNU version-need payloads can pass this typed validator. The separate semantic NEEDED writer is responsible for their interpreted provider and auxiliary names. [Source conditions and target proof](NeededAdmission.lean) · [row interpretation](NeededDynamicPlan.lean) · [typed validation transport](NeededQuality.lean).

`admitted` produces the actual target parse result and a proof of ordinary `validateElfFile` success, with the default empty-segment policy. `bytes_valid` specializes this to the actual `validateBytes` call. The executable `qualify` inspects only the source and proposed words. The witness command reads the source requirements, runs the production simultaneous assignment, and consumes the theorem. Actual production dispatch, the writer's other permissions, empty-segment history, and publication belong to the public caller. [Source-only qualifier and witness](NeededAdmissionWitness.lean).

Three witness runs pass on the shared pool, separate equal pools, and separate pools spelling different names with a joint two-pair request. The latter source with only one of the pairs fails joint code election. The short third pool fails source section qualification. Each positive returns six sparse words. [Literal readout](controls.json).

## Verification and cost

A fresh Lean 4.29.1 audit of the six new modules and four existing research modules checked all 410 owned declarations with a 200,000 heartbeat limit, warnings as errors and at most the usual three standard axioms. The production parent is a source-matched package build of `1fc1742`. The six new Lean modules total 506 physical and 459 nonblank lines. Four borrowed research modules contribute 396 and 362. Counting 71 statically imported production modules as well gives 25,440 physical and 23,016 nonblank lines for the witness command. This measures the Lean source import cone against that parent. It includes erased proofs, excludes Lean's SDK and package dependencies, and retires zero production lines. [Per-module source and artifact hashes](verified.json).

Use a checkout that contains the research package and original commit history, a source-matched production worktree at `1fc1742` with its `lean` Lake package built, and Lean 4.29.1. The verifier retrieves the four historical research sources from Git and recompiles all ten together. The paths below are caller-supplied. The build directory must be new.

```sh
python3 "$PACKAGE/verify.py" --repo "$CHECKOUT" --production "$PRODUCTION" --lean "$LEAN" --out "$BUILD"
```

The AArch64 native provider fixture directory can be regenerated with the existing `needed-substitution/replay.py` and its build instructions in commit `06ec1a7`. The named-pool control derives its source from that directory, produces a fresh work directory below OUTPUT, and prints the generated report path. Use the adjacent file named `before` as NAMED. Re-running the witness requires no native execution once these fixtures exist.

```sh
python3 "$PACKAGE/named-pool-control.py" --lean "$LEAN" --imports "$PRODUCTION/lean/.lake/build/lib/lean" --patchelf "$PATCHELF" --fixture "$FIXTURES" --out "$OUTPUT"
python3 "$PACKAGE/controls.py" --lean "$LEAN" --production "$PRODUCTION" --build "$BUILD" --fixtures "$FIXTURES" --named "$NAMED" --output "$OUTPUT/controls.json"
```
