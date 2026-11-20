# One RUNPATH interpretation for stored and newly written strings

A pathless file exposes two ordered lists through `observe`. Its path list is empty. Setting RUNPATH produces the singleton `[(29, requestedBytes)]` and preserves its other decoded string references in order, with their tags, bytes, duplicates and empty texts. The theorem reads each file starting at its own ELF header. The observation forgets the interleaving between the two lists. For example, moving a sole RUNPATH before a NEEDED occurrence can preserve this meaning. Both current writers happen to append the RUNPATH row. [Reader, constructor and source-domain equality](RunpathChoice.lean)

The runtime reader follows the selected PT_DYNAMIC rows and mapped string pool. Its nine string tags are 1, 14, 15, 29, 0x6ffffefa, 0x6ffffefb, 0x6ffffefc, 0x7ffffffd and 0x7fffffff. `decodeEntry` calls the same bounded CString reader for each such occurrence. The resulting observation can vary when a referent changes even if the raw index stays fixed. This is the research reader's vocabulary. The production class-view comparison elects four tags. [Runtime format](../runtime-newtext/primary/sources/SharedDynamicFormat.lean) · [Tag registry](../runtime-newtext/primary/sources/RoleCore.lean)

`accepts_iff` characterizes the union of two independent source/resource conditions. The stored policy requires the original Boundary, dual DYNAMIC capacity, following terminator, GOT/range constraints and an actual matching CString (including a suffix). The vacant-tail policy requires its original runtime header, PHT and DYNAMIC/pool reads, a spare row and terminator, vacant tail and separation from its elected runtime consumers. Its source can lack the stored policy's section/GOT resources. The result carries the effect and the applicable source-domain proof. The returned policy label identifies which writer produced the bytes. On a stored miss the caller runs the second policy, including its own source selection. If both miss, the command reports the second reason. [Stored source and checker](../installed-pool-path/sources/PoolSlot.lean) · [Vacant-tail source and checker](../single-source-newtext/sources/SingleSourceNewText.lean)

The interface elects runtime dynamic string references. The stored policy separately proves a linking-row read and a protected byte frame. The stronger vacant-tail wrapper separately tracks consumers such as symbol names. This union uses the original runtime-only vacant-tail branch. Other symbol/version consumers, GOT, section readback, full ELF validity, position-dependent flags, old dependency scrubbing and upstream parity remain outside the common guarantee. This matters when a symbol points to an empty name inside the proposed zero tail. [Stronger existing wrapper](../single-source-newtext/sources/SingleSourceRetained.lean)

## Actual command and controls

The CLI's `read FILE` executes the same `observe` used by the proof. `set FILE OUTPUT TEXT` calls the certified choice, writes its bytes on success and prints the chosen policy. The replay writes distinct outputs in a newly reserved directory and verifies a sentinel survives refusal. All three installed AArch64 inputs are SHA-pinned. [CLI](RunpathChoiceMain.lean) · [Inputs, output digests and ordered reader answers](controls.json)

| Input | Request | Choice | Evidence |
| --- | --- | --- | --- |
| apt | `$ORIGIN/lib` | vacant tail | Six retained references and new RUNPATH |
| bluetooth-sendto | `$ORIGIN/../lib` | stored | Eight retained references and new RUNPATH |
| apt | `libc.so.6` | both available, stored preferred | Distinct stored and fresh placements produce the same observed request. This spelling is a policy control. |
| true | `$ORIGIN/lib` | refused | Existing output sentinel preserved |

## Build and replay

Use Lean 4.36.0-rc2 at b35cb10c and mathlib at 25af27fb. Run these commands in this package directory. Supply the absolute paths to the pinned Lake executable, an already initialized matching mathlib checkout, the directory of the three exact ELF inputs, and an unused build directory. The default build reads all 159 required source modules from the repository and its existing tracked source archive, verifies every source digest, and builds and audits the whole dependency graph. The source catalogue records a checked file or archive member for every module. The build also accepts a previously established consistent parent result and its matching olean directory via `--parent-result` and `--parent-olean`. [Builder](build.py) · [Shared checked compiler](../runtime-newtext/build.py) · [Source catalogue and measurements](build.json)

```sh
python3 build.py --lake "$LAKE" --mathlib "$MATHLIB" --out "$BUILD"
python3 replay.py --lake "$LAKE" --mathlib "$MATHLIB" --imports "$BUILD/imports" --bin "$ELF_BIN" --output "$REPLAY"
```

The stored theorem's project source cone contains 153 modules and 17,582 physical lines. The fresh theorem has 43 modules and 5,884 lines. Their intersection has 39 modules and 5,418 lines. The combined theorem has 158 modules and 18,170 lines. With its real CLI the cone is 159 modules, 18,187 physical and 16,492 nonblank lines. Two new Lean files add 139 physical and 122 nonblank lines, including the CLI, checked effect, projection and source-domain proof. Existing implementations remain in the cone. These figures count project source including erased proofs, excluding the SDK/mathlib, manifest, runner and evidence. This closes a shared-observation and applicability question. There is no measured production retirement. [Machine-generated counts and per-module digests](build.json)

The current source makes both branch-to-effect adapters public for the stronger symbol-observation caller. The original c1bac32 build continues to use its exact proof source from [the archived module](history/c1bac32-RunpathChoice.lean.gz). The two definitions have identical bodies.
