# Preserving the previous DYNAMIC table during ordinary ADD

The Nix loader's unmodified entry and an equivalent instruction encoding both work after moving the *declared* DYNAMIC and its strings into the original writable LOAD's page prefix. The program can retain its pathless bootstrap table at its old address through two consecutive edits. Construction uses ELF headers, dynamic rows and storage ownership. The glibc link-map probe is an independent observer.

| Actual normal command | Baseline with instruction election | Structural storage comparator |
|---|---|---|
| Stock, stripped, second ADD | Declared ADD and functioning loader | Same output bytes on these controls |
| Equivalent entry instruction | Publishes, then kernel and explicit Bash crash | Publishes, both Bash calls exit 43 |
| Symbol alias changes LOAD routing | Refuses | Refuses before publication from original scalar rights |
| Adjacent control and equal-value overlap | Publishes | Publishes and both guest paths run |
| Standalone immediate exit 37, prefix occupied | Stock fabc ADD publishes, program exits 37 | Declines, original destination preserved |

On the installed Nix glibc 2.44 the kernel guest reports the pathless live link-map DYNAMIC at RVA 0x3fe18 after both edits. The declared program header points first to 0x3ea30 with `$ORIGIN/../lib`, then to 0x3e5f8 with `$ORIGIN/../lib:$ORIGIN/plugins`. Replacing the glibc entry's `mov x29,#0` with `mov x29,xzr` changes only four bytes and leaves the original program functional. The new command publishes `216c046576eade789cb3bc664fc37881a99f0842fd6f41fc72f3b930859861cb` and retains both observations. The experiment making the live table itself contain RUNPATH triggers glibc's actual startup assertion. See [the registered and live observations](../root-review/README.md) and [seven actual invocations](ordinary.json).

## Construction and source limits

The classifier selects a bare ADD (optionally with output) on ELF64 little-endian AArch64 ET_DYN, nonzero entry, no PT_INTERP. Placement retains the prior elected section and program table agreement, original mapped string pool, singleton path shape, size/alignment bounds, unobstructed zero prefix, all registered page-size conditions and ordinary validation. It excludes intersections of the old table/pool and raw header tables. An original-source byte right compares each proposed moved-symbol scalar to retained fields if the symbol's storage overlaps them. The encoded value comes from its elected moved section. Physical addresses do not select Linux or glibc file bytes. This admits an equal overlap and refuses an effective change to an unrelated LOAD on `alias-one` before publication. The right inspects only the original, proposed addresses and field offsets. A scalar writer error earlier in the existing sequence retains priority. The final routing, validity, relocation, requested strings and other checks still use the existing ordinary readers. An error inside the selected arm returns directly to the caller. [Constructor](BootstrapPrefix.lean) · [Normal dispatch diff against fabc99469](flags.patch).

The declared tables of every preceding edit do not all remain *declared*. A fresh placement occupies a disjoint prefix outside every previously nominal segment. Extending the writable LOAD backwards in the same first page leaves the former nominal bytes at the same mapped coordinates. Bytes in the newly occupied part of the **old rounded mapping** do change. For arbitrary older observed cells, retention also requires compatible metadata/symbol writes and any publication adjustment. The source scalar check covers the current old table/pool, ELF header and elected LOAD fields. It does not enroll arbitrary old code/data or all formerly recognized roots. The source-data criterion here establishes preflight and has nonvacuous normal command/guest evidence; a general independent source hypothesis implying every ordinary final check succeeds has not been proved. The existing [source LOAD-field law](../load-routing/Geometry.lean) covers one component. Full usual path semantics, nominal RELRO membership and absence of external dependencies have distinct observation domains.

## Choice of package contract

A freestanding exit-37 control ignores the old DYNAMIC at run time. Both editors produce runnable outputs with room. Filling the prefix produces a working original; fabc ADD still produces a working output, changing or losing **both** old original-address windows. A fallback demanding preservation of those same windows cannot certify that particular winner. Four independently linked GNU ld freestanding cases without RELRO show the same missed ordinary success; four with RELRO admit this particular placement. All eight earlier outputs run with the new declared path. These are placement limits on this family. They do not establish that no other realization could retain both windows. Ordinary libz (zero entry) keeps its exact prior output. [Other actual commands](nonloader.json) · [Original-address reads](storage.json) · [Independent linked cases](../root-review/freestanding-storage.json).

A caller can specify which old mapped storage matters and ask for construction under that condition. An ordinary fallback is then sound only when it meets those same resources. The reference research API additionally accepts a per-file explicit `Package` callback and watched registers/addresses. Stock fabc command-line arguments carry no application-level enrollment identifying the live bootstrap observation. The classifier is a supported profile for this comparator; substituting it unconditionally would reduce existing ordinary admissions.

## Whole Main and replay

| Normal source closure | Modules | Distinct project import edges | Physical Lean lines |
|---|---:|---:|---:|
| fabc99469 | 146 | 343 | 34,685 |
| Instruction/explicit-package candidate used in this comparison | 147 | 344 | 34,908 |
| Structural comparator | 147 | 344 | 34,840 |

The two changed normal source modules total 1,995 versus 2,063 physical lines. The 68-line reduction is for the default command; the compared research version additionally supports explicit arbitrary per-file registration and watched addresses. No equal-coverage saving is claimed for that extra API. Relative to stock fabc, the structural route adds 155 lines. Three modules were compiled by source reverse in the pinned 4.29.1 SDK. The unchanged 144 original modules came from the shared source-bound parent. No editor native build or production branch change. The attached hashes cover the complete selected Main source and all four compiled facets. This is a research decision comparator.

From this directory run `python3 replay.py LEAN FABC_FLAT_MODULE_PREFIX FABC_NATIVE` on AArch64 Linux with the pinned installed Nix packages. It rebuilds the three changed or dependent modules, checks every selected module's compiled facet hashes, regenerates inputs and uses a private guest directory. The two exported DSO/entry controls in the earlier archive are additional command controls; the primary live reader here is the actual glibc/Bash guest.
