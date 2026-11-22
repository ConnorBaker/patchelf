# Declared DYNAMIC storage for edits to package search paths

On the registered AArch64 executable/DSO, a declared object starts 120 bytes into a 240-byte DYNAMIC section. Replacing the path leaves 160 bytes of active rows through the first NULL. An object of width 40 fits the result. Width 41 needs byte 160 as both an initialized byte and a member of its declared section. The previous editor retained a valid ELF on a supplied compact layout but its path command refused the edit. Changing only the section size on suitable earlier emitted files made the actual package checks succeed. [Independent placement experiment](../declared-extent-independent.json)

Product candidate `d11194a45377c8ad22f607ec3401e7c16eb21619` on `03b09da906d44a3eadba7d2dd90a16b68e1f7c63` extends the selected ordinary `placedStringPool` writer at its existing DYNAMIC cut. FORCE and unforced operations that use this shared placement inherit the same interpretation. Promotion and release status are recorded in the [live plan](../../../../../../current-plan.json). [Exact product diff](storage.patch)

## Which reads determine the result?

Three independently observable quantities matter here. The loader reads active entries through the first NULL. A tool may inspect the declared section extent. A declared or mapped object can read actual bytes beyond the terminator. Changing a marked byte leaves the entire typed encoding and active rows equal while changing the object's backing. Changing only the source section extent from 240 to 160 likewise leaves the typed encoding and rows equal, while a fresh linked `PathNameRole.extent` changes. The existing executable role already pairs rows with an extent. Retaining access to its original backing distinguishes the marked inputs. Appending a typed entry after the first NULL would model an additional entry. [Paired interpretations and digests](representation.json) · [Reader probe](Representation.lean)

The emitter starts with the active row size. It considers the exclusive end of every original object whose actual symbol table entry names this section via `st_shndx`. The maximum is the least upper bound for all demands, including an empty object list and repeated ends. The existing linked-table mover additionally requires a whole number of ELF64 dynamic entries. Rounding the upper bound to 16 bytes gives the least permitted whole-entry extent. Both statements follow from Lean core's `List.max_le_iff` and natural-number arithmetic. [Core proofs](StorageLaw.lean) · [Default branch theorem](DefaultStorage.lean)

Only a protected original file range touching the old post-NULL storage triggers the extra original object traversal. The extension requires backing inside both the original file and planned file. It may occupy space outside the fixed ELF header/program table/section table and the payload writes of other file-backed sections. For a relocated extension the overwritten original bytes at the destination must already agree. The writer places the updated descriptor and original backing before interpreting the ordered section writes. Layouts with no selected table, no triggered original read or no larger declared demand retain the ordinary encoder as applicable. [Actual branch and integration](storage.patch) · [Source-to-emission and retained byte law](StorageBacking.lean)

## Matched normal commands

The request was `--set-rpath '$ORIGIN/../lib/long-directory-name'` with a separate output. Each successful command was checked for default structural validity and the complete original and emitted object bytes, both through the declared file extent and in a new glibc process. Linux executed each successful original and edited program with exit status 53. Failure left the existing destination sentinel intact. The first number in the wire column is the declared size and the second is the active program size. [Fixture generator and process controls](cases.py) · [Source, output and diagnostic receipts](results.json.gz) · [Independent native suite](normal-native-d11194a45/suite/README.md)

| Original width | Prior command | Candidate | Emitted wire |
|---|---|---|---|
| 1, 8, 39, 40 | Success | Byte-identical success | 160 / 160 |
| 41 | Refusal | Success | 176 / 160 |
| 96 | Refusal | Success | 224 / 160 |
| 120 | Refusal | Success | 240 / 160 |
| 121 | Refusal | Refusal, beyond original owner extent | — |

The width-41 and width-96 outputs begin with SHA-256 `e5e11a4ce42e` and `c95f90c1b14b`. A nonzero first available byte and independent marks at offsets 160 and 200 survive the edit. A separately forced layout moves the destination by 16 and admits equal prior backing while refusing unequal prior backing. A conflict with a later declared section or with the section header table refuses even when bytes coincide. These last probes exercise the selected encoder on specified layouts. [Geometry controls](StorageControls.lean) · [Complete observations](results.json.gz)

## Counterexamples and costs

- The first trial used physical overlap to extend the DYNAMIC section for an object declared in another section. A distinct allocated NULL section can describe the same original bytes under the current permissive reader. The actual original and candidate keep DYNAMIC at 160 for a zero shared byte. The physical-only trial produced 176. A marked shared byte still leads the candidate and old command to refuse. A supplied compact layout with only that byte corrected passes the actual occurrence and preparation checks. Preserving physical observations without changing an unrelated owner's extent remains a real opportunity. A PROGBITS peer fails declared overlap validation and a NOBITS peer retains the prior result. [Owner and backing ablations](contrasts.json) · [Supplied compact result](results.json.gz)
- Exact unrounded ends 161 and 216 can pass the occurrence checker and preparation of supplied bytes. A build using those values refuses both actual commands with “incomplete path table”. `MappedPathSet.role` tests the declared width and terminating entry room as part of the ordinary move. Inferring the rounding rule from preparation alone would have missed this distinction. [Unrounded implementation and outcomes](alternatives.py) · [Contrasting checks](results.json.gz)
- The runtime increases by 44 physical Lean lines, from 34,613 to 34,657 across the same 146 native modules and 343 direct imports. All tracked Lean sources including tests increase from 37,525 to 37,569. The native executable grows by 25,616 bytes. Three additional research modules total 146 lines. Together with the complete Main graph they reach 149 modules, 34,803 lines and 346 imports. The three research roots and two affected product roots passed kernel checks. The scoped audit covered 40 declarations. The separate sparse-assignment proof is charged in its own complete cone. [Native build and counts](normal-native-d11194a45/receipt.json) · [All tracked sources](normal-native-d11194a45/shipping-cost.json) · [Bound source and compiler results](results.json.gz) · [Sparse-emission consumer](sparse-emission/)

The witness for `DynamicStorage.extended` uses elected original objects, actual typed layout geometry, and original backing to derive the exact emitter result and equality at every additional byte. Output encoding is computed from those resources. Fresh interpretation after restoration and cleanup belongs at the enclosing command. This leaf proves neither universal placement completeness nor retention of every external consumer. [Source law](StorageBacking.lean) · [Registered public contract comparison](public-contracts/)

To replay against the same parent, use the published 4.29.1 SDK bin directory and a combined 92d native source/facet prefix:

```sh
python3 replay.py --sdk "$SDK" --lib "$NATIVE_92D" --alternatives
```

The runner verifies the parent ledger and all 146 source/interface bindings, rebuilds the two affected product modules plus the three proof modules, checks all five kernels, and exercises the original, candidate and both competing source implementations in temporary directories. The separate native packet records the normal Lake build and package suite. [VM replay](replay.py) · [Native replay and teardown](normal-native-d11194a45/README.md)
