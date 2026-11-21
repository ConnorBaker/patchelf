# A stored path index and the default ELF validator

A valid input to the all-tag certificate can become invalid under the stored-index operation. On a 67,512-byte AArch64 DSO, the actual f04c68c2f constructor changes RUNPATH to RPATH and the final string index from 27 to 29. Both the section-linked table and the runtime string table spell `RIGIN` at 29. A third SHT_STRTAB, elected by its section name `.dynstr`, supplies the default validator's dynamic and symbol name bounds. Its contents deliberately differ from both package tables.

| Named table size | Default source | Default output | Linked-pool source/output | Wire certificate |
|---|---|---|---|---|
| 27 | refuse | refuse | pass/pass | refuse original |
| 28 | pass | refuse | pass/pass | refuse index |
| 29 | pass | refuse | pass/pass | refuse index |
| 30 | pass | pass | pass/pass | pass |
| absent | pass | pass | pass/pass | refuse missing named pool |

Every refusal in the default-validator columns is `parseFailed dynamicOffsetOutOfBounds`. The default `parse` checks the original named pool before the subsequent declared-section-support phase. At size 30 the named table contains a NUL at index 29. The default dynamic-reference predicate requires a strict bound and does not inspect that spelling. At sizes 28 and 29 both package name readers still observe the requested value in the actual output. For every size and the absent case, independently loading the original and emitted DSO with its dependency available through LD_LIBRARY_PATH returned 37. These ten runs establish the tested package behavior. [Input and output hashes, offsets and measurements](cases.json)

The separate `validateBytesAtPools` reading chooses the original `.dynamic.sh_link` and `.dynsym.sh_link`, reads each elected pool, then runs the appropriate validators with those pools. On these inputs its success is compatible with a default parse failure. In ordinary 027b Flags, `storedPathNative` obtains these indices from its own `StoredRunpath.read`, and `storedPathValid` additionally checks the ordinary writer's identity or computed output. This research certificate covers `PackageRpath.Stored.construct`. The table does not claim ordinary Flags emitted these bytes. [Actual validator calls](Probe.lean)

**Source-qualified success.** `Wire.validatedStored` requires a successful old default validation, an original typed string-reference row agreeing with the package's current index, and a source-eligible candidate in both enrolled pools below the named capacity. Old typed validity implies the current index is also below that capacity. The actual selector attempts current first and then ascending numeric candidates. Thus its real winner also fits. `chosenOutput` identifies the returned bytes with that precise plan's `StoredNeeded.emit`. It adds only an erased theorem beside the unmodified f04c writer. [Selection proof](../bounded-choice/Bound.lean) · [Output binding](emission.lean.inc)

The remaining source `Forecast` premises cover the winner below the bound and read only the original image plus assignments for its DYNAMIC span. They license header and exceptional NULL payload reads, require all writes to lie within the elected DYNAMIC section, and identify the original-window projected typed array. Its row count, NULL positions and string-reference classifications agree with the original. Each string-reference index either equals its original value or equals the winner. The theorem uses the derived strict bound in the latter case. Original declared support and existing geometry then transport actual default validation. Coverage is conditional on the actual deterministic source selection. It is an independent schedule/row alignment obligation, not a claim that any permitted package writer meets it. [Source predicates and joined theorem](Certified.lean) · [Change to the existing per-index proof](typed.patch)

`Wire.fromStored` returns the bytes in Type and an erased proof of both the actual stored constructor result and default acceptance. Its executable check applies the weaker per-row condition “old value unchanged or projected index in bounds” at the elected winner. It runs the default validator on the original. It does not call it on the future output. On the size-30 source it returns the exact existing output (SHA-256 `ad405540d73a092a3dac54537135d3cc5c5e02987ed423b3245e0728c1a6705c`). The absent-pool row is an explicit limitation of the reused proof's named-pool witness. The original conservative positive-width SHT_NULL byte permission also remains. Its payload frame and the named index bound concern independent observations. The prior valid NULL alias still distinguishes raw-byte identity from validator success. [Extracting classifier results](require.json) · [Earlier NULL ablation](../../wire-validity/README.md)

| Checked source closure | Modules | Physical lines | Direct project edges |
|---|---:|---:|---:|
| Stored action with erased emitted-byte lemma | 25 | 4,905 | 30 |
| Same action plus default validator | 34 | 9,192 | 64 |
| Previous all-tag default-wire certificate | 49 | 14,810 | 92 |
| Stored action, selector bound and default-wire certificate | 52 | 15,138 | 96 |

The joined result adds 328 reachable lines to the all-tag certificate. It reuses the selector and its package interpretation, without a third spelling comparison or a new storage policy. No production source changes or new native builds are part of this comparison. [Exact source, interface and dependency bindings](final.json)

Run `python3 -B replay.py --repo <research-checkout> --sdk <Lean-4.29.1-bin>` on the AArch64 host with the fixture compiler and objcopy in PATH. The replay builds 30 product leaves and the proof leaves from pinned sources, checks all 52 bindings and the kernel, compiles the two tiny package DSOs, and repeats the table. An exact warm product directory may be passed with `--lower`.
