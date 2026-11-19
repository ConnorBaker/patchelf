# Runtime-only optional PLTGOT file observation

`RuntimeGOT.observe` runs the existing runtime header, PHT and DYNAMIC readers,
then the actual tag-3 selector and unique eight-byte LOAD mapping. Absence returns
`none`; duplicate selectors and unmapped/ambiguous windows remain errors. A present
observation contains the semantic virtual address, mapped file origin and raw
pre-relocation first word. The word is **not** asserted to equal PT_DYNAMIC.

`referent_success` and `observe_present` derive actual observation success from
actual source reader facts plus source mapping, non-wrapping address and file
bounds. `scalar_read` identifies the scalar with the existing bounded span reader.
These are observer acceptance laws, not transformation usefulness.

`StrippedGOTRemoval.remove_present` consumes the actual standalone removal source
resources, source tag-3 selection/mapping/bounds and numeric separation of its
eight file bytes from the changed trailing tag. It derives actual construction
success, same file size and actual target observation of the retained referent.
The absent case requires no GOT-byte clearance. This is a different, narrower
retained observation than the historical static-symbol/watch/code/protection
Effect. It does not establish loader writes, relocation, permission or RELRO
behavior. In particular glibc's PLTGOT writes at +8/+16 are outside this view.

The real stripped `true` source, production-added RUNPATH and Lean-removed result
all have PT_DYNAMIC VA130144/file64608/capacity512 and PLTGOT VA130656/file65120,
raw word0; row counts27/28/27. The raw word differs from PT_DYNAMIC. These are actual
Lean file-reader replays, not execution of ELF by this package. SourceFrame's
separate native test and independent ABI review remain separately owned evidence.

`evidence/replay.json` pins all three inputs and the actual command. The production
edit request was `/tmp/patchelf-stripped-true-runtime/empty-library-directory`;
removal removes that trailing path. `controls.py` creates source-derived absent,
duplicate and unmapped tag controls; their actual outcomes are in controls.json.
The harnesses preserve the original absolute evidence paths. Re-run the observer
with the pinned SDK and any rebuilt consistent import directory:

```
LEAN_PATH=/path/to/consistent/imports lake env lean --run sources/RuntimeGOTMain.lean INPUT...
```

Build `RuntimeGOT.lean` first with `lean -DmaxHeartbeats=200000 -o IMPORTS/RuntimeGOT.olean`.
The removal join also needs the exact stripped-removal sources named in the source
map; do not mix stale reverse dependents. No generated C/object is included.

All four new sources passed default recursion/200k, warning-free, all-owned
standard-axiom audits. The source map computes the actual124-module selected cone
and checks2211 original available bindings for the seven new prerequisite/observer
compilations against the established consistent313 parent. Parent313's original
28318 bindings were independently verified previously. A fresh independent check
of the new leaves is separately pending; this is not124-fresh or313-fresh.

Generated local costs are in cost.json: no production retirement or whole-concision
claim. Failed dependent-certificate/default-recursion attempts are preserved in
`/tmp/patchelf-runtime-got-vicjbv1c/RuntimeGOT-*`; they were abandoned for plain data
plus separate laws rather than raising limits. The selected actual sources use no
sorry, unsafe proof or linter suppression.

## Joint public caller

`StrippedRuntimeRemoval.remove_runtime_useful` is the public joint result. Given
actual source `readBoundary` success, the trailing-path resources, actual source
tag-3 selection and optional source mapping/bounds/eight-byte clearance, it derives
ONE actual `StrippedRemoval.remove` result, unchanged file size, BOTH actual
`RuntimeGOT.observe` results with equal optional referents, and both actual meaning
reads related by the existing `pathMeaning none`. It reuses `meaning_useful` and
unifies the targets through deterministic public computation. The absent branch
requires no referent mapping or clearance. This remains the trailing sole-path
profile and narrower runtime/file observation, not the old complete PathEffect.

The appended joint source passed its complete two-owned standard-axiom audit,
warning-free at default limits. `joint-verified-source-map.json` records127 selected
modules and3175 original available bindings checked for ten new prerequisite/
observer compilations over the established parent. No full127-fresh claim.

The portable entry point does not modify this package. Supply an existing,
**consistent** parent import directory; it creates a new output directory,
fresh-compiles the two observer CLI leaves, reads the input and makes the three
controls there. It asserts the exact mapping diagnostic for the unmapped case.
For the recorded positive source:

```
python3 reproduce.py \
  --input /tmp/patchelf-stripped-true-runtime/original-true \
  --imports /tmp/patchelf-checked-useful-independent-_fzche7v/successor-v8i39zjo/olean \
  --lake /tmp/patchelf-lean-toolchains/lean-4.36.0-rc2-linux_aarch64/bin/lake \
  --mathlib /home/connorbaker/Packages/mathlib4 \
  --out /tmp/runtime-got-fresh-replay
```

The command passed with a new output path; see `evidence/portable-replay.json`.
The first portable attempt omitted Lean's source-root option and failed before
compilation; its stderr remains at `/tmp/patchelf-runtime-got-portable-20261119`.
The corrected harness explicitly supplies `-R`. The earlier absolute-path harnesses
are retained original evidence, not the portable entry point.

## Literal source witness apparatus

`StrippedGOTAdmission.admitRuntimeGOT` attaches the actual source selector and
`mapExtent` result, checks only numeric eight-byte clearance, and returns the
literal source premises required by the joint theorem. `none` is vacuous. It does
not run the writer or inspect predicted output bytes. `JointRemovalMain` obtains
actual source path admission plus this source certificate, invokes
`remove_runtime_useful`, and uses that proof to exclude failure of actual public
`remove` before writing its result. These two witness files are separately charged
50physical/48nonblank in cost.json, not selected implementation or retirement.

The literal witness was executed on the real stripped added-path input62b5af4c;
the actual public output is aa2d7cd3, exactly the earlier standalone output. Exact
stdout certifies the joint; exit0, empty stderr. The interpreter invocation took
23.28s including source elaboration (`evidence/literal-joint-replay.json`). The
literal source map has129 selected modules and3828 checked original available
bindings from12 fresh records over the established parent. This is not129-fresh.

Independent review's separate tag-alias control demonstrates why the optional
resource is substantive: public path removal alone can succeed while PLTGOT[0]
changes15→0 when it aliases the changed tag. The conditional joint excludes it;
a referent at the retained value eight bytes later remains admitted. The
independent source witnesses/replays are separately owned by that review.

## Domain and full source cost

The actual reader imposes its ELF64 AArch64 EXEC/DYN profile; this package does
not equate that profile with universal ELF validity. Source `readBoundary` and
source selector/mapping success are source interpretation obligations. Having
exactly one trailing path is a supported removal profile. Keeping the header,
PHT and pool apart from the changed tag, and keeping the optional GOT window
apart from it, are sufficient realization/retention policies, not necessary ELF
conditions. `None` requested meaning is the existing ordered semantic deletion
and contains none of these coordinates.

The generated actual selected project-source cone is 129 files,
15,559 physical/14,106 nonblank: established parent 117 files, 14,929/13,524;
standalone-removal prerequisites 5 files, 382/350; observer/joint/CLI 5 files, 198/184;
literal witness 2 files, 50/48. Pinned Std/Batteries/Mathlib library source is excluded
from this project-source count. There is no retirement or architecture acceptance.
