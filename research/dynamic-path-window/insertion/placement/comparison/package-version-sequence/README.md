# GNU version meanings across RUNPATH rehome and standalone removal

The request sets a RUNPATH on an admitted pathless file and subsequently removes it. The additional observation reads GNU version requirements and definitions independently through the runtime and numerically linked string pools. It observes provider, auxiliary and definition names through their first NUL. The reader starts again at each file's own header. Numeric pool addresses, section-header offsets and DYNAMIC packing can change while the meanings agree. [Executable paired observer](../package-version-runpath) · [Source-qualified sequence](sources/PackageSequence.lean)

Given a source placement, successful source selection, paired source capture, planned table and pool elections, original removal budget, and the chosen extra source policy, `package_sequence_useful` proves that the actual public sequence succeeds, produces exactly the existing rehome/removal result, and the paired GNU observation succeeds equally on original, intermediate and final bytes. `package_sequence_sound` recovers the source qualifier and these same observations from an actual successful run. The executable selects the original resources once and consumes them for both stages. The independently reopened remover elects a current-file plan. [Source resources and writer](sources/PackageSequence.lean) · [Reopened-reader theorem](sources/RehomeVersionSequence.lean)

The resource family for rehome requires both elected source pools to correspond to the one copied by the constructor. It requires elected table byte support, numeric planned count, bounds, pointer/link agreement and adequate removal clearance. The ordinary stored/fresh caller can admit distinct runtime and linked pool meanings. The default extra source policy here always accepts. A stronger caller must install each additional observation's own permission and prove its retention. The public proof concerns these named readers. Broader version namespaces, application startup and upstream compatibility require their own observations. [Planned elections](sources/PlacedVersionElection.lean) · [Copy and replay](sources/PlacedPackageVersions.lean) · [Removal budget](sources/RemovalVersionBudget.lean)

A rejected draft defined a condition by requiring the desired interpretation whenever a future sequence succeeded. This repeated the source-applicability error and admitted vacuous implications on failures. The retained source type exposes original preparation, actual source capture and numeric placement/clearance fields. Future reads first appear in its derived theorems. The rejected development source SHA begins `bcb05249`. [Final source type](sources/PackageSequence.lean)

## Controls

* On the original no-spare file, request `shared` moves the runtime and linked pool from offset `0x2f0` (107 bytes) to `0x6c0` (114 bytes). The requirements table remains at `0x370`, its section links to index 4, and the section header table remains at 69488. Removal reopens the emitted file and leaves the version meanings equal. The larger-capacity source also succeeds.
* Moving the emitted section-header table as a whole to aligned EOF gives equal paired meanings. Separately pointing only its linked pool row back to the original text also gives equal paired meanings. These are alternate files fed to the executable reader and demonstrate why requiring fixed section coordinates would be excessive.
* Changing only the declared requirements count in the section header distinguishes domains. The preceding sequence succeeds. The strengthened source qualifier refuses before either output file changes. This establishes a restriction on this reader and family. [Exact input/output hashes and geometry](controls.json) · [Byte edits](cover.py) · [Actual invocations](replay.py)

## Verification and cost

The verified 390-module parent supplies 387 unchanged source-consistent modules to the 407-module check. Twenty modules were compiled for this result, including a separate historical comparator. Compiler dependencies yielded 5,312 fresh transitive bindings, each checked against the actual recorded compilation environment. The 409 owned declarations passed the standard three-axiom check. No full cold rebuild was performed. The portable four-root source union contains 400 modules. Reconstruction on the verified parent found 380 reusable and 20 requiring compilation. [Verification](verification.json) · [Source manifest](sources.json.gz)

The historical comparison proves identical returned `Except` values for all source inputs of the original qualifier and original sequence under the retained query policy. Sharing the source preparation adds 27 physical lines across that same legacy CLI cone, from 32,162 to 32,189. The stronger GNU CLI uses 395 project modules and 33,592 physical lines. It has an additional observable contract and can refuse files accepted by the legacy sequence. There is no measured speedup or production code retirement. The comparator itself is outside the public CLI import cone. [Complete measured roots](cost.json) · [All-input comparison](comparison/QualifiedProjection.lean)

## Replay

Supply the research repository containing the pinned sibling source packages, a Lean 4.36.0-rc2 Lake executable, and its matching mathlib checkout. The builder hashes every source and uses the recorded archive member when necessary. An optional `--parent-imports` can reuse a verified artifact only when its entire project ancestry also has the recorded identity. `--prepare-only` reconstructs sources without invoking Lean.

```sh
python3 build.py --repo "$REPO" --out "$BUILD" --lake "$LAKE" --mathlib "$MATHLIB"
gzip -dc fixtures/original.elf.gz > "$BUILD/original.elf"
gzip -dc fixtures/larger.elf.gz > "$BUILD/larger.elf"
python3 replay.py --lake "$LAKE" --mathlib "$MATHLIB" --imports "$BUILD/imports" \
  --new "$BUILD/source/PackageSequenceMain.lean" --old "$BUILD/source/RehomeSequenceMain.lean" \
  --reader "$BUILD/source/PackageVersionMain.lean" --original "$BUILD/original.elf" \
  --larger "$BUILD/larger.elf" --out "$BUILD/replay"
```
