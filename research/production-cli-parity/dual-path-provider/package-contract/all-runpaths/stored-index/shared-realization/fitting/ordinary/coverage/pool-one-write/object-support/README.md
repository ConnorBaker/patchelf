# Original object supports on the one-write growing-path realization

`SingleSource.fromOriginalObjects src raw force` enrolls the original ELF's declared file-backed object definitions and each mapped role's own runtime definitions. On success, the inherited `Agreement.selected` identifies the exact result of `Single.moveRawPool`. The linked names, per-page mapped rows and ordered names, and the new object observations all concern those same emitted bytes. The new proof uses the production `objectValues` and `objectPayload` readers.

For every original world and every role in its original order, `ObjectAgreement.objects` proves a successful original read and the same successful pair of value lists on the emitted file. The emitted reader elects its own ELF view and the page layers at those indices through `phtWorlds .both`. It receives the two lists of object identities and locations elected on the original. Separately, every original declared file slice retained in the linked observation compares equal. [Integrated endpoint](JoinedObjects.lean) · [Exact reader and source qualifier](ObjectRead.lean)

The qualifier computes sparse projected header fields and LOAD selections and reads original bytes at the projected supports. It uses the licensed assignment equation for a disjoint file window and the sparse assignment value for an overlapping window. Zero-fill, contiguous file backing and the per-byte initial-image fallback are the three branches of the real memory observation. The mixed branch reuses core `List.forIn'_congr` on the actual loop. Agreement of initial values across different file origins is allowed. The source policy requires the original bytes at the proposed physical support to survive the assignments. A write that repairs an otherwise different value can fall outside this policy. [Source frames](ObjectBytes.lean) · [Prior zero-fill law](../../zstd/zero-fill/ZeroFill.lean)

| Forced request `$ORIGIN/../lib` | Result |
|---|---|
| Installed Conda libz and libzstd | Source certificate succeeds for five registered page worlds on each file. Complete emitted buffers equal the prior one-write references. A separate call freshly elects both complete `initialObjects` meanings and finds equality. |
| Sorted overlapping LOADs, equal DYNAMIC rows | Both mapped 31-row tables satisfy the prior contract. The object qualifier refuses. `static_ltree`, table 25 symbol 114, spans 1152 bytes starting at VA 0x18d00. The first physical address is 0x1bd00 in both elections. An assignment changes an enrolled byte. |
| Sorted alternative, nonzero object | A four-byte object at VA 0x1cbb8 reads `01 00 00 00` from file offsets 0x1fbb8 and 0x1cbb8 respectively. The complete certificate and fresh complete object comparison succeed. This synthetic control narrows the overlapping RW segment to avoid disturbing five unrelated real objects. Loader execution was outside this experiment. |

**Remaining re-election.** Product `MappedPathSet.initialObjectsAt` first runs `pathObjects`, checks every returned file span and appends the result of `structuredObjects` to the linked observation. It then iterates the freshly elected page/role lists, running `objectValues` and `runtimeObjectValues`. The general result here still needs fresh `pathNameSource` success on the emitted file, ordered page/role coverage in both directions, the complete declared election, and the structured-object identities. In particular, `objectRowsAt` reads type, size, shndx, symbol value, owner allocation flags, kind and extent. `structuredObject` additionally tests binding, visibility and whole-DYNAMIC coverage across the linked and mapped roles. The two installed originals have precisely one symbol referencing the moved dynstr section, a zero-sized STT_SECTION. That fact alone leaves the other rows and role elections open.

The independent reviewer changed only emitted libzstd byte 1050164, making the local symbol `zeroFilled.0` STT_NOTYPE. Payload readings at all ten original role contexts remained equal, while fresh `pathObjects` dropped from 123 to 122 and `initialObjects` differed. None of the 359 planned assignments writes the distinguishing byte. [Independent mutation, source hashes and replay](../independent/object-roster/README.md)

**Runtime roster frame.** The separately priced `fromOriginalWithRosters` retains the same selected project and its object agreement and uses `withRuntimeRosters` to qualify all original roles at their projected page selections. For any fresh source/role with that projected view and layers, if its maximum symbol count and `dynamicValue DT_SYMTAB` result agree with the original's, the actual `runtimeObjects` reader has exactly the same result, including errors. The zero-count branch returns the empty list independently of the table contents. For positive counts the qualifier licenses the complete actual mapped symbol-table window at a projected contiguous origin. The proof reuses the production decoder over the proved table value. All four sources qualify, including the adverse payload case. The remaining count is the maximum of the name vectors elected from the actual symbol-count sources. The frame does not derive their election from matching path strings. The product's full `retainChanged` also checks runtime relocations. [Runtime table frame](RuntimeRoster.lean) · [Ordered-role instantiation](RosterJoin.lean)

| Public source cone | Modules | Physical lines | Direct project imports |
|---|---:|---:|---:|
| Prior Joint | 77 | 18,158 | 137 |
| JoinedObjects | 81 | 18,359 | 142 |
| Both object endpoints together | 83 | 18,439 | 145 |

The 201-line increase comprises 177 new lines and 24 imported from the prior zero-fill proof. The optional runtime roster frame adds 80. Production code and dependencies outside the matched project and Lean SDK are unchanged. Independent libzstd control execution, including source qualification and fresh full re-election, took 154.83 seconds under shared load. One instrumented run spent 125.137 seconds on the existing Joint qualifier, 0.060 seconds on the declared roster and file supports, and 2.718 seconds on the first role. The last figure covers one role only.

**Replay.** Use the pinned Lean 4.29.1 SDK bin directory. For an existing matched Joint prefix and its product lower, run the command below. Pass `--product-source DIR` if the product sources and compiler interfaces are in separate directories. The driver verifies the 77 parent sources and all recorded parent facets, strictly recompiles all six leaves, checks resolved project imports and output hashes, kernel-checks both endpoints, reconstructs the four originals, and compares the exact writer outputs and actual readings. `--cases nonzero ordered-equal` runs the two distinguishing controls. [Bindings](bindings.json.gz) · [Image hashes and expected outputs](results.json)

```sh
python3 replay.py --sdk "$SDK_BIN" --upper "$JOINT_PREFIX" --lower "$PRODUCT_PREFIX"
```

For a verified product source/facet tree, the parent's optional switch first reconstructs the Joint proof from its canonical sources, then invokes this driver. Omit the two named object cases to run all four.

```sh
python3 ../lean/replay.py "$SDK_BIN" "$PRODUCT_TREE" --cases --object-support nonzero ordered-equal
```
