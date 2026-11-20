# Fitted version-resource reader: retain the existing separation

Comparison parent: production source `055b7bcb`. The proposed shared reader is
**not elected production**. Its patch and actual caller build are preserved here.

The concrete caller is `MappedPathSet.spellingPlan` → `versionResources`
([source](../../../lean/Patchelf/Elf/MappedPathSet.lean#L314)). The source-only
fitted producer needs resolved names and byte supports; the later
`checkElected` → `PathVersionNeeds.check` also obtains the semantic version
requirements on the source and candidate. `CLI.PathOccurrences.check` performs
another final version check. This is repeated acquisition, rather than two
independent implementations of the version-chain interpreter: both current
paths already use `MappedRequirements.demandRows`.

`candidate.patch` factors the original section/world/role acquisition into
`PathVersionNeeds.interpret`, parameterized by a consumer of actual decoded
`DemandEntry` values. Semantic `atSource` projects requirements; the fitted
resource consumer projects protected spans/names and retains its VERSYM reads.
This preserves the semantic-only reader's narrower error domain: it does not
force source write-resource checks or VERSYM acquisition into every query.

Measured complete actual `Patchelf.Main` source cone:

| Version | Modules | Physical lines | Nonblank lines |
| --- | ---: | ---: | ---: |
| Original | 103 | 28,742 | 25,759 |
| Shared prototype | 103 | 28,749 | 25,765 |

No imports change. All five affected source-reverse callers compiled strictly,
using the actual built parent's compiler setup and fresh bindings:
`PathVersionNeeds`, `MappedPathSet`, `CLI.PathOccurrences`, `CLI.Flags`, and
`Main`. This is a source-to-Main compiler comparison, **not a second full native
CLI build or a full-suite result**. The fresh semantic projection has universal
all-input equality with the previous `atSource`: `MeaningEquality.semantic_same`
is `rfl`, compiled with standard axioms only. Resource projection equality is
finite evidence here; no universal equivalence of that projection is claimed.

The scoped native harness invokes the real old/new `versionResources` on the
same supplied `View`/`PathNameSource`, with one mapped world and one parent
containing 1,024 or 65,535 linked auxiliary records. These are synthetic reader
inputs, not native ELF loader controls. All four runs exit zero with identical
observations. The maximum yields 1,048,576 protected one-byte spans. In each run
an equal-value overlapping write is licensed, a conflicting overlap is refused,
and an unprotected source byte remains writable. No timing conclusion follows
from these single runs. See `result.json` for exact observations and hashes.

The proposed factoring grows the normal source by seven lines and still
constructs the same supports. It also still reacquires the original semantics
at the later checks. Eliminating that acquisition requires an explicit cached
original meaning passed through the actual candidate/final-publication APIs;
this prototype does not implement or justify that larger change. Accordingly,
retain the existing separation. Contiguous physical-span coalescing is another
possible implementation, but this comparison neither elects it nor supplies
its bounds/error/licensing equivalence. In particular, a blanket no-overlap
rule would lose the tested equal-write capability.

## Replay

Supply a source-consistent **built original** `055b7bcb` donor (including `.lake`
compiler setups, IR, C objects, native linker traces, and its SDK), and a new
output directory. No private path is built into the runner:

```sh
python3 replay.py --repo /path/to/patchelf \
  --donor /path/to/built-original/lean \
  --lean /path/to/lean-4.29.1/bin/lean --out /new/evidence
```

The runner checks every source in the Main roster against the pinned Git
revision, extracts a separate candidate, applies the patch, compiles all five
reverse callers, builds two narrowly linked native helpers against the same
23-module lower cone, and checks the four controls and semantic equality.
It inherits unchanged artifacts from the supplied consistent parent; this is
not a cold proof of that parent's provenance. Source/reader/profile and final
operation usefulness remain separate obligations. Nothing here strengthens
the fitted producer's existing source-only theorem into whole normal success.

The first clean-extraction replay omitted the root `version` file consumed by
`Flags` through `include_str`; that run failed there and is retained as a
harness failure, not a candidate failure. The corrected runner extracts this
pinned input too. Earlier development link attempts with a private `main` and
then the wrong module mode failed before the public module helper was built;
they provide no execution credit.

A second portable attempt compiled all five callers and passed native controls,
but its non-module proof setup omitted private-data facets needed for reduction.
The corrected runner explicitly supplies those existing lower facets. Neither
failed harness attempt is reported as an operation or proof success.
