# Useful actual i386 path removal

Source cut `0cafa85e` proves `ClassView.removePaths_source_useful` and `removeDynamicStrings_source_useful`: `I386RemovalUseful` over the original file implies the actual helper succeeds with `StoredNeeded.emit input words`. The latter is the real `removeDynamicStrings input [] true` operation. `removeDynamicStrings_source_absent` separately proves byte identity when all elected tables contain no path. These are core-helper theorems; the current production flags, publication checks and IO are not yet migrated.

The same actual source reader elects linked and each loaded DYNAMIC view. Its source record retains that election and erased read equations. Each view stably filters its own path rows, retaining its own nonpath order and values, rather than requiring agreement with another view. The assignments retain the original NULL residual. Source resources establish assignment compatibility, original row-copy provenance, source table/pool/PHT frames and fresh source-reader election. They contain no target checker success or writer WP.

This source family is i386 with a positive, correctly sized PLT REL table, absent MAIN REL/RELA and RELR coordinates, and no relative implicit-addend sites. This is a sufficient implementation profile, not necessary ELF validity. The actual relocation observer is used at both ends, with its full record bytes and implicit-site semantics; a small selector factoring has an exact `rfl` comparison with the extracted original body. Other formats, arbitrary MIPS slot-relative adjustments and general relocation families are not covered by the whole useful theorem. Raw stable filtering remains conditional on source-copy provenance.

`RuntimeRemovalWholeWitness.lean` constructs the source resources before running the target computation, consumes both actual useful theorems, and executes the same helpers. Five originals and five repeated-absence inputs pass. The four sorted path sources all emit `e30f39de…`; the independently differing linked/loaded names (`libchoice.so`/`libsecond.so`) emit `54092ea3…`. The latter retains each view independently. Source constructor nonvacuity is finite evidence, separate from the universal library theorem.

Independent `readelf -sW` and `-rW` outputs agree on all five pairs. Twelve guest runs on the four sorted outputs return 127 without providers, 35 with provider a and 88 with provider b. These are finite loader controls. The first guest harness omitted executable permissions on its IO-created files; staging chmod fixed that without changing bytes. See `incidents.json`.

`report.json` and lossless `bindings.json.gz` record the actual 19-project-module closure: 4,560 physical/4,075 nonblank lines, including proofs. Thirteen source-reverse modules were rebuilt and six retained modules have unchanged whole source-transitive closure against `988ce955`. The whole audit checks 2,595 owned declarations against the three standard axioms. Compiler setup records provide 447 actual transitive artifact-family paths. Hashes were reconstructed from the final isolated, monotonically built prefix; they were not captured at compilation start. This provenance limit is explicit. No full production build or binary-size saving follows.

`source-costs.json` records the incremental four changed/new sources; diagnostics, audit, comparison extraction and replay support are counted separately in `support-costs.json`. Earlier failed proof/build attempts remain private evidence and receive no retirement credit.

Replay after building the immutable source cut with the pinned SDK (the runner verifies all selected source hashes; it is not a cold builder):

```sh
python3 replay.py --lake /path/to/lean-4.29.1/bin/lake \
  --lean-root /path/to/checkout/lean --rows /path/to/sorted/rows \
  --distinct /path/to/distinct/runnable --out /new/output-directory \
  --qemu /path/to/qemu-i386-static --sysroot /path/to/i686-sysroot
```

The five input digests and output digests are in `report.json`; providers a/b must be in the rows directory. QEMU arguments are optional. Paths are explicit and inputs are rehashed after each execution. The runner strictly checks the audit, original-reader correspondence and literal witness, then tests actual removal and byte-identical repeated absence.
