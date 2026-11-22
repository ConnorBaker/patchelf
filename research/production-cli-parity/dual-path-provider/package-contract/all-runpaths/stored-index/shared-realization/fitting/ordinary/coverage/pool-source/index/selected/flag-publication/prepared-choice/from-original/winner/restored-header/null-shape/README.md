# Which observations see a NULL section’s payload?

On the selected 599b3eb9f product, restoring byte 983144 of the marked 43 libzstd changes the typed parser’s section-zero payload from `00` to `ab`. Structural validation succeeds both times. A proof requiring equality of the decoded files would exclude this case. The validator instead observes section names, types, selected contents and loader geometry. It never inspects the contents of a raw NULL section. The marked source explicitly gives section zero a one-byte range at that offset. Its matched control keeps the original zero offset and length. [Typed transport](RestoreNull.lean) · [Complete digests and observations](evidence.json)

`RestoreNull.structural` takes a common ELF header, program header array and section header array. Each non-NULL row must produce the same decoded section on both arrays. From validity and loader geometry of the first interpretation it derives both for the second. The equation covers every NULL row regardless of position, section name or raw payload. Section-name lookup uses the real section-name string table. Dynamic and symbol lookups use their respective type selectors. The LOAD-coverage predicate explicitly accepts NULL. The Lean proof reuses `sectionFromShdr_type`, `Array.findIdx?_map` and the selected validator’s existing mathematical characterization. [Projection and geometry proofs](RestoreNull.lean) · [Default validator characterization](../../../../../../../../../../../../../../../../../../lean-api-audits/ordered-edit-observation/retag/empty-support/WireValidation.lean)

| Controlled image pair | Section-zero payload in stored and restored images | First named `.dynstr` | Typed string table | Default validator |
| --- | --- | --- | --- | --- |
| Standard marked 43 | empty / empty | 4 | present | accepts both |
| NULL row covers the mark | 00 / ab | 4 | present | accepts both |
| Only row zero carries the name `.dynstr` | 00 / ab | 0 | absent | accepts both |
| Same name relocation, row zero changed to PROGBITS | 00 / ab | 0 | absent | rejects both with `shdr0NotNull` |

The last two rows mutate completed files solely to distinguish lookup by name, lookup by content kind, and the parser’s section-zero rule. The positive one-byte descriptor characterizes the selected program's behavior on those bytes. The source mark at 983144 exercises the actual stored publication path but defeats the older growth qualifier. The prior qualified 43 winners at 1048719 and 1101855 are recorded separately. [Observation driver](ProbeNull.lean) · [Executable controls](replay.py) · [Original qualification and actual winner](../../original-holes-validity/README.md)

The theorem concerns the typed part of the default validator. Its caller must also establish actual header reads, section-table equality, non-NULL reads and declared wire backing and disjointness. Even two separately valid inputs can restore an invalid header when the original understates its header size. [Header counterexample](../README.md) · [Actual stored/restored wire proof](../../restored-support/ValidHole.lean) · [Public FORCE application](../../restored-support/ChoiceValidity.patch)

The pre-existing `WireValidation` project closure contains 15 modules, 5,744 physical lines and 37 distinct import edges. Importing the theorem adds one 130-line proof module and one direct edge. The resulting closure is 16 modules, 5,874 lines and 38 edges. These are proof imports, with zero production code changes. The separate executable probe uses nine lines. The complete chooser additionally needs its byte-support and public-application proofs. [Verified module and facet bindings](bindings.json.gz) · [Exact costs](evidence.json)

Reproduce with Lean 4.29.1, the source-and-facet 599b3eb9f product prefix, and the six files `43-mark`, `body`, `restored`, `43-null`, `body-null`, `restored-null` from the stored-winner experiment. [Original fixture derivation](../../restored-support/fixtures.py) · [Stored and restored byte writer](../../restored-support/Examine.lean) The script recompiles the two historical proof dependencies and both new modules, checks their kernels, runs all ten observations and matches the recorded digests. [Replay script](replay.py) · [Owned declaration audit](Audit.lean)

```sh
python3 replay.py --sdk "$SDK_BIN" --product "$PRODUCT_LIB" --images "$IMAGES"
```

The same distinction lets the default validator accept every byte append on an originally valid file, including when a clipped NULL payload gains bytes. [Append theorem and failed converses](growth/README.md)
