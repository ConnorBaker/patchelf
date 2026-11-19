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
