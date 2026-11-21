# Reaching MIPS growth from the original executable

For the 25-byte forced RPATH request `/nonexistent:$ORIGIN/libs`, both package mains satisfy an original-file condition that reduces the complete `setClassPath` result to the existing MIPS growth continuation. This accounts for both earlier choices, including when the earlier insertion actually produces an ELF. The proof compares the entire returned `Except` value. [Selection equation](Dispatch.lean) · [Original-to-placement theorem](Original.lean)

The source qualifier obtains the selected DYNAMIC row and resolves its original spelling in the linked pool. That spelling is 12 bytes; it is too short for this request. On MIPS the fitting branch cannot use the i386 allocation alternative. Independently, the selected DYNSYM section occupies 192 bytes, with a 16-byte symbol record. The earlier insertion's final `retainedPathStorage` check requires exactly one record. Its success is impossible for **every candidate file**, including one produced when the preceding insertion succeeds. This argument permits preceding readers to fail with other diagnostics and requires no construction or future read in the source qualifier. The symbol-count restriction belongs to selection in this implementation. Programs with several symbols are valid ELF and can fulfill the path request. [Reader inversions](Early.lean)

| Original fixture | Source append predicate | Earlier insertion | Full earlier choice | Source-derived growing branch |
|---|---|---|---|---|
| Free backing | true | succeeds | retained-storage check refuses | reached |
| Occupied backing | true | refuses on occupied backing | same refusal | reached |

The parent route trace records the earlier diagnostic and success separately. Both mains have a dormant reference into the old spelling. All 12 bytes of that spelling have original read rights. The existing `sourceClean` theorem therefore proves the actual `mipsPathSource` returns the original buffer. On that same buffer the existing `SourceLayout` and `publicPlacement` results establish an emitted allocation image, its file size, the copied pool plus requested text and terminator, and the exact finishing continuation the public setter calls. Finishing and all retained guard successes remain obligations beyond this selection theorem. The covered-spelling identity applies to these mains; the nonidentity provider scrub has its own source requirements. [Initial layout](../source-layout/README.md) · [Earlier commands](../results.json)

A source-layout certificate alone does not determine which writer runs. Change only the request to the existing `/nonexistent`. Both unchanged executables still pass the identical layout qualifier, while actual `replaceSlot` and `setClassPath` both return the original bytes. The new source qualifier declines at the width test. These two cases independently exercise the earlier identity result; the 25-byte positive cases construct the proof from the original without executing either prior placement or a target check. [Four cases](Cases.lean) · [Recorded results](cases.log)

The two selection proofs compile directly against both unmodified 67896975 and the parent field-image variant. For 678, the replay gives the anonymous growth continuation a local name and unfolds it at the final equality. It checks the original product artifact for every transitive module. The allocation-image theorem uses the field-image source fork. No production or native code changed in this packet.

| Compiled root | Modules | Physical Lean lines | Direct project edges |
|---|---:|---:|---:|
| Patched complete setter and both earlier-choice exclusions | 55 | 19,681 | 114 |
| Plus actual source-qualified original-to-placement theorem | 71 | 21,009 | 138 |
| Plus original-file qualification and controls | 74 | 21,130 | 142 |

The new theorem code costs 144 lines over three modules; the fixture and executable source qualification add 49. The patched setter already costs 53 modules and 19,556 lines. The unmodified setter costs 53 modules and 19,471 lines. Its two proof modules add 136 lines, including 11 lines for the anonymous continuation adaptation, giving 55 modules and 19,607 lines. These are increases in proved coverage. No code retirement is claimed. [Source and artifact bindings](bindings.json)

Run the parent's `replay.py --public-growth --sdk SDK --base LIB` with its recorded original 678 compiler prefix. It reconstructs the fixtures and patched dependencies before checking the unchanged-product selection proof and the complete patched proof. For a previously verified parent prefix with source-layout modules in `LEAN_PATH`, run `rebind.py --base LIB free.elf occupied.elf` directly. [Parent replay](../replay.py)
